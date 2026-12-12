package frontend

import (
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/schema"
)

func TestTemporalUnsupported(t *testing.T) {
	for _, tc := range []struct {
		d    dialect.Dialect
		expr string
	}{
		{dialect.Postgres, `ts + INTERVAL '1 month'`},
		{dialect.Postgres, `ts + INTERVAL '99999999999999999 days'`},
		{dialect.Postgres, `ts + $1::interval`},
		{dialect.Postgres, `ts + 'interval:1 day'`},
		{dialect.Postgres, `DATE_TRUNC($1, ts)`},
		{dialect.Postgres, `DATE_TRUNC('day', ts, 'Asia/Jerusalem')`},
		{dialect.Postgres, `ts AT TIME ZONE 'America/New_York'`},
		{dialect.Postgres, `TIMESTAMP '2024-02-30'`},
		{dialect.Postgres, `CLOCK_TIMESTAMP()`},
		{dialect.MySQL, `DATE_SUB(ts, INTERVAL 1 YEAR)`},
		{dialect.MySQL, `DATE_ADD(ts, INTERVAL ? DAY)`},
		{dialect.MySQL, `SYSDATE()`},
		{dialect.MySQL, `CONVERT_TZ(ts, '+00:00', 'Asia/Jerusalem')`},
		{dialect.MySQL, `CONVERT_TZ(ts, '+00:00', '+04:60')`},
	} {
		s, _, err := schema.ParseDDL(tc.d, "CREATE TABLE t(ts TIMESTAMP)")
		if err != nil {
			t.Fatal(err)
		}
		query := "SELECT " + tc.expr + " FROM t"
		pa := AnalyzePair(tc.d, query, query, s, AnalyzeOptions{SymbolicNow: true})
		if pa.CanVerify() || pa.StructurallyIdentical || !pa.Q1.HasBlocking() {
			t.Errorf("expected blocked %s: %+v", query, pa)
		}
	}
}

func TestTemporalAnalysis(t *testing.T) {
	s, _, err := schema.ParseDDL(dialect.Postgres, "CREATE TABLE t(ts TIMESTAMPTZ)")
	if err != nil {
		t.Fatal(err)
	}
	const q1 = `SELECT DATE_TRUNC('day', ts, 'UTC') FROM t WHERE ts > NOW() - INTERVAL '7 days'`
	const q2 = `SELECT DATE(ts)::timestamp FROM t WHERE ts > CURRENT_TIMESTAMP - INTERVAL '1 week'`
	pa := AnalyzePair(dialect.Postgres, q1, q2, s, AnalyzeOptions{SymbolicNow: true})
	if !pa.CanVerify() || hasCode(pa.Issues, CodeUninterpretedFunction) {
		t.Fatalf("expected exact temporal expressions: %+v", pa.Issues)
	}
	pa = AnalyzePair(dialect.Postgres, q1, q2, s, AnalyzeOptions{SymbolicNow: true, TimeZone: "Asia/Jerusalem"})
	if pa.CanVerify() || !hasCode(pa.Issues, CodeUnsupportedExpr) {
		t.Fatalf("expected unsupported session zone: %+v", pa.Issues)
	}
}
