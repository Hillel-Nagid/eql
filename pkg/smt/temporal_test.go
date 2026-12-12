package smt_test

import (
	"context"
	"testing"
	"time"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
	"eql/pkg/schema"
	"eql/pkg/smt"
)

func TestTemporalTransforms(t *testing.T) {
	const pgDDL = `CREATE TABLE t(id INT PRIMARY KEY, ts TIMESTAMP, d DATE)`
	const myDDL = `CREATE TABLE t(id INT PRIMARY KEY, ts DATETIME(6), d DATE, stamp TIMESTAMP(6))`
	for _, tc := range []struct {
		name        string
		d           dialect.Dialect
		left, right string
		want        smt.Status
	}{
		{"floor before epoch", dialect.Postgres, `DATE(TIMESTAMP '1969-12-31 23:59:59.999999')`, `DATE '1969-12-31'`, smt.StatusUnsat},
		{"cast truncation", dialect.Postgres, `DATE_TRUNC('day', ts)`, `ts::date::timestamp`, smt.StatusUnsat},
		{"case promotion", dialect.Postgres, `CASE WHEN d IS NOT NULL THEN d ELSE ts END`, `COALESCE(d::timestamp, ts)`, smt.StatusUnsat},
		{"coalesce promotion", dialect.Postgres, `COALESCE(d, ts)`, `COALESCE(d::timestamp, ts)`, smt.StatusUnsat},
		{"explicit UTC", dialect.Postgres, `DATE_TRUNC('day', ts AT TIME ZONE 'UTC', 'UTC')`, `ts::date::timestamp`, smt.StatusUnsat},
		{"instant offset", dialect.Postgres, `TIMESTAMPTZ '2024-03-01 01:30:00+02:00'::date`, `DATE '2024-02-29'`, smt.StatusUnsat},
		{"wall clock", dialect.Postgres, `TIMESTAMP '2024-03-01 01:30:00+02:00'::date`, `DATE '2024-03-01'`, smt.StatusUnsat},
		{"calendar date promotion", dialect.Postgres, `d + INTERVAL '1' DAY`, `(d + 1)::timestamp`, smt.StatusUnsat},
		{"shift", dialect.Postgres, `ts + INTERVAL '1 day'`, `INTERVAL '24 hours' + ts`, smt.StatusUnsat},
		{"strict shift", dialect.Postgres, `(ts - INTERVAL '1 microsecond') IS NULL`, `ts IS NULL`, smt.StatusUnsat},
		{"ISO week", dialect.Postgres, `DATE_TRUNC('week', TIMESTAMP '1969-12-31 23:59:59')`, `TIMESTAMP '1969-12-29'`, smt.StatusUnsat},
		{"leap month", dialect.Postgres, `DATE_TRUNC('month', TIMESTAMP '2000-02-29')`, `TIMESTAMP '2000-02-01'`, smt.StatusUnsat},
		{"quarter", dialect.Postgres, `DATE_TRUNC('quarter', TIMESTAMP '1900-12-31')`, `TIMESTAMP '1900-10-01'`, smt.StatusUnsat},
		{"year", dialect.Postgres, `DATE_TRUNC('year', TIMESTAMP '1969-01-31')`, `TIMESTAMP '1969-01-01'`, smt.StatusUnsat},
		{"symbolic month", dialect.Postgres, `DATE_TRUNC('month', ts) = TIMESTAMP '2024-02-01'`, `ts >= '2024-02-01' AND ts < '2024-03-01'`, smt.StatusUnsat},
		{"aggregate", dialect.Postgres, `DATE_TRUNC('day', MAX(ts))`, `MAX(ts)::date::timestamp`, smt.StatusUnsat},
		{"different durations", dialect.Postgres, `ts - INTERVAL '1 hour'`, `ts - INTERVAL '1 minute'`, smt.StatusSat},
		{"MySQL datetime", dialect.MySQL, `DATE(ts)`, `CAST(ts AS DATE)`, smt.StatusUnsat},
		{"MySQL offsets", dialect.MySQL, `CONVERT_TZ(CAST('2024-03-01 01:30:00' AS DATETIME), '+02:30', '-01:00')`, `CAST('2024-02-29 22:00:00' AS DATETIME)`, smt.StatusUnsat},
		{"MySQL offset outside range", dialect.MySQL, `CONVERT_TZ(DATE '1969-12-31', '+00:00', '+02:00')`, `CAST('1969-12-31 00:00:00' AS DATETIME)`, smt.StatusUnsat},
		{"MySQL unequal offsets", dialect.MySQL, `CONVERT_TZ(ts, '+00:00', '+02:00')`, `CONVERT_TZ(ts, '+00:00', '-02:00')`, smt.StatusSat},
		{"MySQL IF promotion", dialect.MySQL, `IF(d IS NOT NULL, d, ts)`, `COALESCE(CAST(d AS DATETIME), ts)`, smt.StatusUnsat},
		{"MySQL crossing midnight", dialect.MySQL, `DATEDIFF('1970-01-01 00:00:00', '1969-12-31 23:59:59')`, `1`, smt.StatusUnsat},
		{"MySQL shift", dialect.MySQL, `DATE_SUB(ts, INTERVAL 1 DAY)`, `TIMESTAMPADD(HOUR, -24, ts)`, smt.StatusUnsat},
		{"MySQL overflow", dialect.MySQL, `DATE '9999-12-31' + INTERVAL 1 DAY IS NULL`, `1 = 1`, smt.StatusUnsat},
	} {
		t.Run(tc.name, func(t *testing.T) {
			ddl := pgDDL
			if tc.d == dialect.MySQL {
				ddl = myDDL
			}
			out := runVerify(t, tc.d, ddl, "SELECT "+tc.left+" FROM t", "SELECT "+tc.right+" FROM t", 1)
			if out.Status != tc.want {
				t.Fatalf("expected %s, got %+v: %+v", tc.want, out, out.Counterexample)
			}
		})
	}
}

func TestTemporalRanges(t *testing.T) {
	for _, tc := range []struct {
		d             dialect.Dialect
		tp, condition string
	}{
		{dialect.Postgres, `DATE`, `v < '1000-01-01'`},
		{dialect.Postgres, `TIMESTAMP`, `v < '1970-01-01'`},
		{dialect.Postgres, `TIMESTAMP`, `v > '9999-12-31 23:59:59.999999'`},
		{dialect.MySQL, `DATETIME(6)`, `v = '1969-12-31 23:59:59.999999'`},
		{dialect.MySQL, `DATETIME(6)`, `v = '9999-12-31 23:59:59.999999'`},
		{dialect.MySQL, `TIMESTAMP(6)`, `v = '2038-01-19 03:14:07.000001'`},
	} {
		out := runVerify(t, tc.d, "CREATE TABLE t(v "+tc.tp+")", "SELECT v FROM t WHERE "+tc.condition,
			"SELECT v FROM t WHERE 1 = 0", 1)
		if out.Status != smt.StatusSat {
			t.Errorf("%s %s %s: missing witness: %+v", tc.d, tc.tp, tc.condition, out)
		}
	}
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		out := runVerify(t, d, "CREATE TABLE t(v TIMESTAMP(6))",
			`SELECT v FROM t WHERE DATE(v) = '2024-02-29'`,
			`SELECT v FROM t WHERE v >= '2024-02-29' AND v < '2024-03-01'`, 2)
		if out.Status != smt.StatusUnsat {
			t.Errorf("%s leap day range: %+v", d, out)
		}
	}
}

func TestSharedTemporalClock(t *testing.T) {
	for _, d := range []dialect.Dialect{dialect.MySQL, dialect.Postgres} {
		s, _, err := schema.ParseDDL(d, "CREATE TABLE t(id INT)")
		if err != nil {
			t.Fatal(err)
		}
		const q1 = `SELECT DATE(NOW()), NOW() FROM t`
		const q2 = `SELECT CURRENT_DATE, CURRENT_TIMESTAMP FROM t`
		if frontend.AnalyzePair(d, q1, q2, s, frontend.AnalyzeOptions{}).CanVerify() {
			t.Fatal("clock should be blocked by default")
		}
		pa := frontend.AnalyzePair(d, q1, q2, s, frontend.AnalyzeOptions{SymbolicNow: true, TimeZone: "UTC"})
		if !pa.CanVerify() {
			t.Fatalf("%s: %+v", d, pa.BlockingIssues())
		}
		out := smt.NewEngine("z3").VerifyAtBound(context.Background(), smt.VerifyRequest{
			Dialect: d, Schema: s, Bound: 2, Timeout: 5 * time.Second, Q1: pa.Q1.IR, Q2: pa.Q2.IR,
		})
		if out.Status != smt.StatusUnsat {
			t.Fatalf("%s: expected one shared clock, got %+v", d, out)
		}
	}
}
