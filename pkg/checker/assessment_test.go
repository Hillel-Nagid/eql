package checker

import (
	"context"
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/schema"
)

func TestApplicationContract(t *testing.T) {
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		req := Request{DDL: "CREATE TABLE t(id INT PRIMARY KEY, x DECIMAL(10,2), y DECIMAL(12,3))", Dialect: d, ApplicationContract: &ApplicationContract{}, MaxBound: 2}
		for _, pair := range [][2]string{
			{"SELECT id AS a FROM t", "SELECT id AS b FROM t"},
			{"SELECT x AS total FROM t", "SELECT y AS total FROM t"},
			{"SELECT x AS total FROM t", "SELECT COALESCE(x,0) AS total FROM t"},
			{"SELECT id FROM t ORDER BY id", "SELECT id FROM t"},
			{"SELECT id FROM t WHERE id = :k", "SELECT id FROM t WHERE id = :other"},
			{"SELECT id FROM t WHERE x = :k", "SELECT id FROM t WHERE y = :k"},
		} {
			req.Q1, req.Q2 = pair[0], pair[1]
			r := Check(context.Background(), req)
			if r.ApplicationStatus != "changed" || r.Verdict != VerdictInvalidQuery || len(r.ContractDifferences) == 0 {
				t.Fatalf("%s %v: %+v", d, pair, r)
			}
		}
		req.Q1, req.Q2 = "SELECT id FROM t", "SELECT id FROM t"
		req.ApplicationContract.Cardinality = "zero_or_one"
		if r := Check(context.Background(), req); r.ApplicationStatus != "changed" || r.Counterexample == nil {
			t.Fatalf("two rows: %+v", r)
		}
		req.Q1, req.Q2 = "SELECT COUNT(*) AS n FROM t", "SELECT COUNT(*) AS n FROM t"
		req.ApplicationContract.Cardinality = "one"
		if r := Check(context.Background(), req); r.ApplicationStatus != "preserved_bounded" {
			t.Fatalf("COUNT: %+v", r)
		}
		req.Q1 = "SELECT COUNT(*) AS n FROM t WHERE id=:id"
		req.Q2, req.Bindings = req.Q1, map[string]string{"id": "id"}
		if r := Check(t.Context(), req); r.ApplicationStatus != "preserved_bounded" {
			t.Fatalf("COUNT with bindings: %+v", r)
		}
	}
}

func TestEvidenceScopeAndCoverage(t *testing.T) {
	req := Request{DDL: "CREATE TABLE t(id INT PRIMARY KEY)", Q1: "SELECT id FROM t ORDER BY id LIMIT 50", Q2: "SELECT id FROM t ORDER BY id LIMIT 51", MaxBound: 2}
	r := Check(context.Background(), req)
	if r.Coverage != "insufficient" || r.NextAction != ActionDifferentialTest || r.SafeToAutoAccept {
		t.Fatalf("%+v", r)
	}
	req.StaticOnly = true
	r = Check(context.Background(), req)
	if r.Inspection == nil || len(r.Inspection.Constraints) == 0 || !r.Inspection.Q1.HasLimit || len(r.Bounds) != 0 {
		t.Fatalf("%+v", r)
	}
	q := "-- name: List :many\nWITH b AS (SELECT id FROM t) SELECT id FROM b"
	r = CheckFragment(context.Background(), FragmentRequest{Dialect: dialect.Postgres, DDL: req.DDL, Q1: q, Q2: q + " WHERE id=2", TargetCTE: "b"})
	if r.Scope != "fragment" || r.Coverage != "partial" || r.NextAction != ActionCheck || r.Verdict != VerdictEquivalent {
		t.Fatalf("%+v", r)
	}
}

func TestInvalidStructuredSchemaIsBlocking(t *testing.T) {
	r := Check(context.Background(), Request{Q1: "SELECT 1", Q2: "SELECT 1", Schema: &schema.Schema{Tables: []schema.Table{{Name: "t"}, {Name: "t"}}}})
	if r.Verdict != VerdictInvalidQuery || len(r.BlockingIssues) == 0 {
		t.Fatalf("%+v", r)
	}
}
