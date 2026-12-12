package checker

import (
	"context"
	"strings"
	"testing"

	"eql/pkg/dialect"
)

const (
	edgeDDL = `CREATE TABLE edges (src int, dst int)`
	series  = `WITH RECURSIVE r(n) AS (VALUES (1) UNION ALL SELECT r.n + 1 FROM r WHERE n < 4) SELECT * FROM r`
)

func TestRecursiveDepthAndMultiplicity(t *testing.T) {
	skipIfNoZ3(t)
	req := Request{DDL: edgeDDL, Q1: series, Q2: "VALUES (1), (2), (3)", MaxBound: 1}
	r := CheckRecursive(context.Background(), req, 2)
	if r.Verdict != VerdictEquivalentBounded || !strings.Contains(r.Summary, "recursion_bound=2") {
		t.Fatalf("expected exactly seed + two steps: %+v", r)
	}
	r = CheckRecursive(context.Background(), req, 3)
	if r.Verdict != VerdictNotEquivalent || r.Counterexample == nil || len(r.Counterexample.Q1Result.Rows) != 4 {
		t.Fatalf("expected a fourth row: %+v", r)
	}
	req.Q1 = `WITH RECURSIVE r AS (SELECT 1 AS n UNION ALL SELECT n FROM r) SELECT n FROM r`
	req.Q2 = "VALUES (1), (1), (1)"
	if r = CheckRecursive(context.Background(), req, 2); r.Verdict != VerdictEquivalentBounded {
		t.Fatalf("duplicate paths were lost: %+v", r)
	}
}

func TestRecursiveJoin(t *testing.T) {
	skipIfNoZ3(t)
	req := Request{DDL: edgeDDL, MaxBound: 2,
		Q1: `WITH RECURSIVE path(x,y) AS (
			SELECT src,dst FROM edges
			UNION ALL SELECT p.x,e.dst FROM edges e JOIN path p ON p.y = e.src
		) SELECT * FROM path`,
		Q2: `SELECT src,dst FROM edges UNION ALL SELECT a.src,b.dst FROM edges a JOIN edges b ON a.dst=b.src`,
	}
	if r := CheckRecursive(context.Background(), req, 1); r.Verdict != VerdictEquivalentBounded {
		t.Fatalf("one-hop expansion: %+v", r)
	}
	if r := CheckRecursive(context.Background(), req, 8); r.Verdict != VerdictUnsupported {
		t.Fatalf("exponential unrolling must be capped: %+v", r)
	}
}

func TestRecursiveScope(t *testing.T) {
	req := Request{DDL: edgeDDL, Q1: series, Q2: series, StaticOnly: true}
	r := CheckRecursive(context.Background(), req, 2)
	if r.Verdict != VerdictEquivalentBounded || strings.Contains(r.Summary, "all cardinalities") || r.Method != "bounded_recursive" {
		t.Fatalf("canonical shortcut must still be depth-bounded: %+v", r)
	}
	for _, q := range []string{
		strings.Replace(series, "UNION ALL", "UNION", 1),
		strings.Replace(series, "VALUES (1)", "SELECT n FROM r", 1),
		strings.Replace(series, "FROM r WHERE", "FROM r, r b WHERE", 1),
		strings.Replace(series, "FROM r WHERE", "FROM r JOIN r b ON TRUE WHERE", 1),
		strings.Replace(series, "r.n + 1", "(SELECT n FROM r)", 1),
		strings.Replace(series, "r.n + 1", "COUNT(*)", 1),
		strings.Replace(series, "r.n + 1", "random()", 1),
		strings.Replace(series, "n < 4", "n < 4 LIMIT 2", 1),
		strings.Replace(series, "r(n)", "s AS (SELECT 1), r(n)", 1),
	} {
		req.Q1 = q
		if r = CheckRecursive(context.Background(), req, 2); r.Verdict != VerdictUnsupported || len(r.BlockingIssues) == 0 {
			t.Errorf("expected unsupported %s: %+v", q, r)
		}
	}
	req.Q1 = series
	for _, depth := range []int{-1, 0, MaxRecursionBound + 1} {
		if r = CheckRecursive(context.Background(), req, depth); r.Verdict != VerdictUnsupported {
			t.Errorf("expected unsupported depth %d: %+v", depth, r)
		}
	}
	req.LiveValidator = alwaysSpuriousValidator{}
	if r = CheckRecursive(context.Background(), req, 1); r.Verdict != VerdictUnsupported {
		t.Fatalf("live validation must not run on truncated queries: %+v", r)
	}
	req.Dialect, req.LiveValidator = "other", nil
	if r = CheckRecursive(context.Background(), req, 1); r.Verdict != VerdictUnsupported {
		t.Fatalf("expected unsupported dialect: %+v", r)
	}
}

func TestMySQLRecursive(t *testing.T) {
	skipIfNoZ3(t)
	req := Request{Dialect: dialect.MySQL, DDL: edgeDDL, MaxBound: 2,
		Q1: "WITH RECURSIVE `r`(n) AS (SELECT 1 UNION ALL SELECT r.n+1 FROM `r` WHERE n<4) SELECT * FROM r",
		Q2: "SELECT 1 UNION ALL SELECT 2 UNION ALL SELECT 3"}
	if r := CheckRecursive(context.Background(), req, 2); r.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected seed + two steps: %+v", r)
	}
	if r := CheckRecursive(context.Background(), req, 3); r.Verdict != VerdictNotEquivalent || r.Counterexample == nil {
		t.Fatalf("expected an extra row: %+v", r)
	}
	req.Q1 = `WITH RECURSIVE path(x,y) AS (
		SELECT src,dst FROM edges UNION ALL
		SELECT p.x,e.dst FROM edges e JOIN path p ON p.y = e.src
	) SELECT * FROM path`
	req.Q2 = `SELECT src,dst FROM edges UNION ALL SELECT a.src,b.dst FROM edges a JOIN edges b ON a.dst=b.src`
	if r := CheckRecursive(context.Background(), req, 1); r.Verdict != VerdictEquivalentBounded {
		t.Fatalf("one-step join: %+v", r)
	}
	for _, q := range []string{
		strings.Replace(req.Q1, "UNION ALL", "UNION", 1),
		strings.Replace(req.Q1, "JOIN path", "LEFT JOIN path", 1),
		strings.Replace(req.Q1, "edges e", "path e", 1),
		strings.Replace(req.Q1, "SELECT p.x", "SELECT RAND()", 1),
		strings.Replace(req.Q1, "SELECT p.x", "SELECT (SELECT x FROM path)", 1),
	} {
		req.Q1 = q
		if r := CheckRecursive(context.Background(), req, 1); r.Verdict != VerdictUnsupported {
			t.Errorf("expected unsupported %s: %+v", q, r)
		}
	}
}
