package smt_test

import (
	"slices"
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/smt"
)

func explainPair(t *testing.T, ddl, q1, q2 string, bound int) *smt.Counterexample {
	t.Helper()
	out := runVerify(t, dialect.Postgres, ddl, q1, q2, bound)
	if out.Status != smt.StatusSat || out.Counterexample == nil || out.Counterexample.Explanation == nil {
		t.Fatalf("missing explained counterexample: %+v", out)
	}
	ce := out.Counterexample
	x := ce.Explanation
	if x.Repair == "" || x.Reason == "" || len(x.Witness) == 0 ||
		len(x.Q1) != len(ce.Q1Result.Rows) || len(x.Q2) != len(ce.Q2Result.Rows) {
		t.Fatalf("incomplete explanation: %+v", x)
	}
	return ce
}

func TestLineageThroughSortLimitAndCTE(t *testing.T) {
	const base = `WITH c AS (SELECT id FROM t WHERE id > 0) SELECT id FROM c ORDER BY id `
	ce := explainPair(t, `CREATE TABLE t (id INT PRIMARY KEY)`,
		base+`ASC LIMIT 1`, base+`DESC LIMIT 1`, 2)
	x := ce.Explanation
	if x.Classification != "limit" || len(x.Q1[0].Sources) != 1 || len(x.Q2[0].Sources) != 1 {
		t.Fatalf("expected sliced rows, got %+v", x)
	}
	for i, src := range []smt.RowRef{x.Q1[0].Sources[0], x.Q2[0].Sources[0]} {
		result := []smt.QueryOutput{ce.Q1Result, ce.Q2Result}[i]
		if src.Table != "t" || ce.Tables[0].Rows[src.Row][0] != result.Rows[0][0] {
			t.Fatalf("sort lost source identity: %+v, %+v", x, ce)
		}
	}
}

func TestLineageJoinGroupAndPadding(t *testing.T) {
	ddl := `CREATE TABLE a(id INT PRIMARY KEY); CREATE TABLE b(id INT PRIMARY KEY, k INT NOT NULL)`
	ce := explainPair(t, ddl,
		`SELECT a.id, COUNT(*) FROM a JOIN b ON a.id = b.k GROUP BY a.id HAVING COUNT(*) > 1`,
		`SELECT a.id, COUNT(*) FROM a JOIN b ON a.id = b.k GROUP BY a.id HAVING COUNT(*) > 2`, 2)
	x := ce.Explanation
	if x.Classification != "aggregation" || len(x.Q1[0].Sources) != 3 {
		t.Fatalf("expected matching group only: %+v", x)
	}
	for _, r := range x.Q1[0].Sources {
		tbl, col := 0, 0
		if r.Table == "b" {
			tbl, col = 1, 1
		}
		if ce.Tables[tbl].Rows[r.Row][col] != ce.Q1Result.Rows[0][0] {
			t.Fatalf("unrelated source in group: %+v, %+v", r, ce)
		}
	}
	ce = explainPair(t, ddl, `SELECT a.id FROM a LEFT JOIN b ON a.id = b.k`,
		`SELECT a.id FROM a JOIN b ON a.id = b.k`, 1)
	x = ce.Explanation
	if x.Classification != "outer_join" || !slices.Equal(x.Q1[0].Sources, []smt.RowRef{{Table: "a", Row: 0}}) {
		t.Fatalf("padding must not invent a right source: %+v", x)
	}
}

func TestLineageNullSubqueryRejection(t *testing.T) {
	ce := explainPair(t, `CREATE TABLE a(id INT PRIMARY KEY); CREATE TABLE b(id INT)`,
		`SELECT id FROM a WHERE NOT EXISTS (SELECT id FROM b WHERE b.id = a.id)`,
		`SELECT id FROM a WHERE id NOT IN (SELECT id FROM b)`, 1)
	x := ce.Explanation
	if x.Classification != "null_semantics" || x.ReasonCode != "NULL_REJECTION" || x.FirstDivergence == nil || !slices.ContainsFunc(x.Rejected, func(r smt.RejectedRow) bool {
		return r.Query == "q2" && r.Unknown && slices.Contains(r.Operators, "NOT IN") &&
			slices.Contains(r.Sources, smt.RowRef{Table: "b", Row: 0})
	}) {
		t.Fatalf("expected actual UNKNOWN input witness: %+v", x)
	}
}

func TestLineageDuplicateAndOrder(t *testing.T) {
	ce := explainPair(t, `CREATE TABLE t(id INT PRIMARY KEY, k INT NOT NULL)`,
		`SELECT k FROM t`, `SELECT DISTINCT k FROM t`, 2)
	x := ce.Explanation
	if x.Classification != "multiplicity" || len(x.Witness) != 3 ||
		x.ReasonCode != "DUPLICATE_ELIMINATION" || x.FirstDivergence == nil || x.FirstDivergence.Q2 != "DISTINCT" ||
		x.Q1[0].Sources[0] == x.Q1[1].Sources[0] || len(x.Rejected) != 1 || x.Rejected[0].Operator != "DISTINCT" {
		t.Fatalf("expected two distinct contributing input slots: %+v", x)
	}
	ce = explainPair(t, `CREATE TABLE t(id INT PRIMARY KEY)`,
		`SELECT id FROM t ORDER BY id`, `SELECT id FROM t ORDER BY id DESC`, 2)
	x = ce.Explanation
	if x.Classification != "order" || x.Q1[0].Sources[0] != x.Q2[1].Sources[0] {
		t.Fatalf("expected reordered outputs with stable source identity: %+v", x)
	}
}

func TestLineageGlobalAggregateEmptyInput(t *testing.T) {
	ce := explainPair(t, `CREATE TABLE t(id INT PRIMARY KEY)`,
		`SELECT COUNT(*) FROM t`, `SELECT COUNT(*) FROM t GROUP BY id`, 1)
	if x := ce.Explanation; x.Classification != "aggregation" || len(x.Q1[0].Sources) != 0 {
		t.Fatalf("empty aggregate invented an input: %+v", x)
	}
}
