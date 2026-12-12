package smt_test

import (
	"context"
	"testing"

	"eql/pkg/smt"
)

func TestChangedSubtreeLiftsBoundedProof(t *testing.T) {
	req := scaleRequest(t, `CREATE TABLE t (id int); CREATE TABLE big (id int);`,
		`SELECT d.id FROM (SELECT id FROM t WHERE id > 1) d CROSS JOIN big b`,
		`SELECT d.id FROM (SELECT id FROM t WHERE NOT (id <= 1)) d CROSS JOIN big b`)
	req.Bound = 200
	req.TableBounds = map[string]int{"t": 2}
	req.MaxEncodingCost = 1000
	full, err := smt.EstimateEncodingCost(req)
	if err != nil || full <= req.MaxEncodingCost {
		t.Fatalf("expected full encoding to exceed budget: %d %v", full, err)
	}
	got := smt.NewEngine("").VerifyAtBound(context.Background(), req)
	scope := got.ProofScope
	if got.Status != smt.StatusUnsat || scope == nil || scope.Path != "root.input.left.input.input" ||
		scope.Bound != 200 || scope.Semantics != "bag" || len(scope.TableBounds) != 1 || scope.TableBounds["t"] != 2 {
		t.Fatalf("got %+v, scope %+v", got, scope)
	}
}

func TestLocalWitnessCannotEscape(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want smt.Status
	}{
		{"0", smt.StatusUnsat},
		{"x * 2", smt.StatusSat},
	} {
		req := scaleRequest(t, `CREATE TABLE t (id int)`,
			`SELECT `+tc.expr+` FROM (SELECT 1 AS x FROM t) d`,
			`SELECT `+tc.expr+` FROM (SELECT 2 AS x FROM t) d`)
		got := smt.NewEngine("").VerifyAtBound(context.Background(), req)
		if got.Status != tc.want || got.ProofScope != nil {
			t.Fatal(got)
		}
		if tc.want == smt.StatusSat && got.Counterexample.Q2Result.Rows[0][0] != int64(4) {
			t.Fatalf("not a whole-query witness: %+v", got.Counterexample)
		}
	}
}

func TestCompositionPreservesListAndCTEScope(t *testing.T) {
	for _, pair := range [][2]string{
		{`SELECT id FROM t ORDER BY id LIMIT 1`, `SELECT id FROM t ORDER BY id DESC LIMIT 1`},
		{`WITH a AS (SELECT 1 AS id FROM t) SELECT id FROM a`,
			`WITH a AS (SELECT 2 AS id FROM t) SELECT id FROM a`},
		{`SELECT t.id FROM t JOIN t b ON b.id = t.id`,
			`SELECT t.id FROM t LEFT JOIN t b ON b.id = t.id`},
	} {
		req := scaleRequest(t, `CREATE TABLE t (id int)`, pair[0], pair[1])
		got := smt.NewEngine("").VerifyAtBound(context.Background(), req)
		if got.Status != smt.StatusSat || got.ProofScope != nil {
			t.Fatalf("%v: %+v", pair, got)
		}
	}
}
