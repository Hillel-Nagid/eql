package smt_test

import (
	"context"
	"strings"
	"testing"

	"eql/pkg/smt"
)

func TestKeyJoinCompressionAndProjection(t *testing.T) {
	ddl := `CREATE TABLE a (id int, k int);
	        CREATE TABLE b (id int, k int, v int, UNIQUE (k,id));`
	query := `SELECT b.v, a.id, b.v FROM a LEFT JOIN b ON a.id=b.id AND b.k=a.k`
	// The extra arithmetic makes this an ordinary, unfused full-width plan.
	other := `SELECT b.v+0, a.id, b.v FROM a LEFT JOIN b ON a.id=b.id AND b.k=a.k+0`
	req := scaleRequest(t, ddl, query, other)
	got := smt.NewEngine("").VerifyAtBound(context.Background(), req)
	if got.Status != smt.StatusUnsat {
		t.Fatalf("keyed join differs from full matrix: %+v", got)
	}
	req.CheckOverflow = true // force slot-preserving full matrix
	full, err := smt.EstimateEncodingCost(req)
	if err != nil || full <= got.EncodingCost {
		t.Fatalf("keyed cost %d, full cost %d, err=%v", got.EncodingCost, full, err)
	}
}

func TestKeyJoinMustNotAssumeUniqueness(t *testing.T) {
	for _, tc := range []struct {
		key string
		on  string
	}{
		{"UNIQUE (k,id)", "a.id=b.id"},
		{"UNIQUE (id)", "a.id IS NOT DISTINCT FROM b.id"},
		{"UNIQUE (id)", "a.id=b.id OR a.k=b.k"},
	} {
		req := scaleRequest(t, `CREATE TABLE a (id int, k int);
		        CREATE TABLE b (id int, k int, `+tc.key+`);`,
			`SELECT a.id FROM a LEFT JOIN b ON `+tc.on, `SELECT id FROM a`)
		req.Bound = 2
		got := smt.NewEngine("").VerifyAtBound(context.Background(), req)
		if got.Status != smt.StatusSat {
			t.Fatalf("missing duplicate match for %v: %+v", tc, got)
		}
	}
}

func TestMemoizationSharesOnlyTypedTermsWithinScript(t *testing.T) {
	s := smt.NewScript()
	x := smt.Add(smt.Var("a", smt.SortInt), smt.Var("b", smt.SortInt))
	a, b := s.Bind("a", x), s.Bind("b", x)
	if a != b || strings.Count(s.Render(nil), "(+ a b)") != 1 {
		t.Fatal("duplicate binding", s.Render(nil))
	}
	x.Sort = smt.SortReal
	if s.Bind("c", x).Raw == a.Raw {
		t.Fatal("sort erased")
	}
}

func TestLongInListDoesNotExpandThreeValuedTerms(t *testing.T) {
	req := scaleRequest(t, `CREATE TABLE a (id int)`,
		`SELECT id FROM a WHERE id IN (`+strings.Repeat("1,", 120)+`NULL)`,
		`SELECT id FROM a WHERE id=1`)
	got := smt.NewEngine("").VerifyAtBound(context.Background(), req)
	if got.Status != smt.StatusUnsat {
		t.Fatal(got)
	}
}
