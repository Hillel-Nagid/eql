package smt_test

import (
	"context"
	"fmt"
	"testing"
	"time"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
	"eql/pkg/ir"
	"eql/pkg/schema"
	"eql/pkg/smt"
)

const numericDDL = `CREATE TABLE ledger (x INT NOT NULL, y BIGINT, amount NUMERIC(36,18));`

func TestExactNumericLiterals(t *testing.T) {
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		const a, b = "123456789012345678.123456789012345678", "123456789012345678.123456789012345679"
		q1, q2 := "SELECT "+a+" FROM ledger", "SELECT "+b+" FROM ledger"
		s, _, err := schema.ParseDDL(d, numericDDL)
		if err != nil {
			t.Fatal(err)
		}
		pair := frontend.AnalyzePair(d, q1, q2, s, frontend.AnalyzeOptions{MaxBound: 1})
		if ir.CanonicalString(pair.Q1.IR) == ir.CanonicalString(pair.Q2.IR) {
			t.Fatalf("%s: distinct decimal literals have same canonical form", d)
		}
		res := runVerifyOpts(t, d, numericDDL, q1, q2, 1, true, true)
		ce := res.Counterexample
		if res.Status != smt.StatusSat || fmt.Sprint(ce.Q1Result.Rows) != "[["+a+"]]" || fmt.Sprint(ce.Q2Result.Rows) != "[["+b+"]]" {
			t.Fatalf("%s: exact witness lost: %+v %+v", d, res, ce)
		}
	}
	res := runVerifyOpts(t, dialect.Postgres, numericDDL,
		"SELECT 1/2 FROM ledger", "SELECT 1.0/2 FROM ledger", 1, true, true)
	if res.Status != smt.StatusSat {
		t.Fatalf("integer and numeric division: %+v", res)
	}
}

func TestGuardedRuntimeErrors(t *testing.T) {
	for _, tc := range []struct {
		q1, q2, err string
	}{
		{"SELECT 1/x FROM ledger", "SELECT 1/NULLIF(x,0) FROM ledger", "division by zero"},
		{"SELECT 1.0/x FROM ledger", "SELECT 1.0/NULLIF(x,0) FROM ledger", "division by zero"},
		{"SELECT 1%x FROM ledger", "SELECT 1%NULLIF(x,0) FROM ledger", "division by zero"},
		{"SELECT CASE WHEN x=0 THEN NULL ELSE 1/x END FROM ledger", "SELECT 1/NULLIF(x,0) FROM ledger", ""},
		{"SELECT CASE WHEN x=2147483647 THEN x ELSE x+1-1 END FROM ledger", "SELECT x FROM ledger", ""},
		{"SELECT COALESCE(x,x+1) FROM ledger", "SELECT x FROM ledger", ""},
		{"SELECT x + (SELECT 0 FROM ledger) FROM ledger", "SELECT x FROM ledger", "scalar subquery returned multiple rows"},
		{"SELECT CASE WHEN x=x THEN x ELSE (SELECT x FROM ledger) END FROM ledger", "SELECT x FROM ledger", ""},
		{"SELECT x FROM ledger WHERE x<>0 AND 1/x=1", "SELECT x FROM ledger WHERE x=1", ""},
		{"SELECT 1/COUNT(*) FROM ledger HAVING COUNT(*)>0", "SELECT 1/NULLIF(COUNT(*),0) FROM ledger HAVING COUNT(*)>0", ""},
		{"SELECT SUM(x+1) FROM ledger WHERE x<2147483647", "SELECT SUM(x)+COUNT(*) FROM ledger WHERE x<2147483647", ""},
		{"SELECT SUM(x+1) FROM ledger", "SELECT SUM(x)+COUNT(*) FROM ledger", "numeric overflow"},
		{"SELECT ROUND(SUM(amount),2) FROM ledger", "SELECT CAST(SUM(amount) AS NUMERIC(38,2)) FROM ledger", ""},
		{"SELECT x FROM ledger GROUP BY x HAVING ROUND(SUM(amount),2)>0", "SELECT x FROM ledger GROUP BY x HAVING CAST(SUM(amount) AS NUMERIC(38,2))>0", ""},
	} {
		t.Run(tc.q1, func(t *testing.T) {
			res := runVerifyOpts(t, dialect.Postgres, numericDDL, tc.q1, tc.q2, 2, true, true)
			if tc.err == "" {
				if res.Status != smt.StatusUnsat {
					t.Fatalf("wanted equivalent: %+v, %+v", res, res.Counterexample)
				}
			} else if res.Status != smt.StatusSat || res.Counterexample.Q1Error != tc.err || res.Counterexample.Q2Error != "" {
				t.Fatalf("wanted %s: %+v, %+v", tc.err, res, res.Counterexample)
			}
		})
	}
	res := runVerifyOpts(t, dialect.MySQL, numericDDL, "SELECT 1/x, 1 DIV x, 1%x FROM ledger",
		"SELECT 1/NULLIF(x,0), 1 DIV NULLIF(x,0), 1%NULLIF(x,0) FROM ledger", 1, true, true)
	if res.Status != smt.StatusUnsat {
		t.Fatalf("MySQL SELECT division by zero should be NULL: %+v, %+v", res, res.Counterexample)
	}
}

func TestNumericPromotionAndRanges(t *testing.T) {
	for _, tc := range []struct {
		d      dialect.Dialect
		q1, q2 string
		ovf    bool
	}{
		{dialect.Postgres, "SELECT s+1-1 FROM t", "SELECT s FROM t", false},
		{dialect.Postgres, "SELECT s+1::smallint-1 FROM t", "SELECT s FROM t", true},
		{dialect.Postgres, "SELECT x+2147483648-2147483648 FROM t", "SELECT x FROM t", false},
		{dialect.Postgres, "SELECT y+1-1 FROM t", "SELECT y FROM t", true},
		{dialect.Postgres, "SELECT y / (-1) FROM t", "SELECT -y::numeric FROM t", true},
		{dialect.Postgres, "SELECT 2147483647+1 FROM t", "SELECT 2147483648 FROM t", true},
		{dialect.Postgres, "SELECT CAST(99.995 AS NUMERIC(4,2)) FROM t", "SELECT 100 FROM t", true},
		{dialect.Postgres, "SELECT CAST(-1.5 AS INT) FROM t", "SELECT -2 FROM t", false},
		{dialect.Postgres, "SELECT SUM(y)/2 FROM t", "SELECT SUM(y)/2.0 FROM t", false},
		{dialect.Postgres, "SELECT SUM(y)+1-1 FROM t", "SELECT SUM(y) FROM t", false},
		{dialect.Postgres, "SELECT SUM(x)+2147483647-2147483647 FROM t", "SELECT SUM(x) FROM t", false},
		{dialect.Postgres, "SELECT x FROM t WHERE 32768 = ANY($1::smallint[])", "SELECT x FROM t WHERE false", false},
		{dialect.Postgres, "SELECT x FROM t WHERE $1::smallint > 32767", "SELECT x FROM t WHERE false", false},
		{dialect.Postgres, "SELECT CASE WHEN x=0 THEN 1 ELSE 0.125 END FROM t", "SELECT CASE WHEN x=0 THEN 1.0 ELSE 0.125 END FROM t", false},
		{dialect.MySQL, "SELECT x+1-1 FROM t", "SELECT x FROM t", false},
		{dialect.MySQL, "SELECT y+1-1 FROM t", "SELECT y FROM t", true},
		{dialect.MySQL, "SELECT 18446744073709551615 + 1 FROM t", "SELECT 18446744073709551616 FROM t", true},
		{dialect.MySQL, "SELECT CAST(-1 AS UNSIGNED) FROM t", "SELECT 18446744073709551615 FROM t", false},
		{dialect.MySQL, "SELECT CAST(18446744073709551615 AS SIGNED) FROM t", "SELECT -1 FROM t", false},
		{dialect.MySQL, "SELECT CAST(99.995 AS DECIMAL(4,2)) FROM t", "SELECT 99.99 FROM t", false},
		{dialect.MySQL, "SELECT 1.5 DIV 0.5, -1.5 % 1 FROM t", "SELECT 3, -0.5 FROM t", false},
	} {
		t.Run(string(tc.d)+"/"+tc.q1, func(t *testing.T) {
			res := runVerifyOpts(t, tc.d, "CREATE TABLE t(s SMALLINT, x INT, y BIGINT)", tc.q1, tc.q2, 1, true, true)
			if tc.ovf {
				if res.Status != smt.StatusSat || !res.Counterexample.Q1Overflow || res.Counterexample.Q2Overflow {
					t.Fatalf("wanted asymmetric overflow: %+v %+v", res, res.Counterexample)
				}
			} else if res.Status != smt.StatusUnsat {
				t.Fatalf("wanted equivalent: %+v %+v", res, res.Counterexample)
			}
		})
	}
}

func TestUnsignedBigIntDomain(t *testing.T) {
	s, _, err := schema.ParseDDL(dialect.MySQL, "CREATE TABLE t (y BIGINT NOT NULL)")
	if err != nil {
		t.Fatal(err)
	}
	s.Tables[0].Columns[0].Unsigned = true
	for _, tc := range []struct{ q1, q2, witness string }{
		{"SELECT y FROM t WHERE y < 0", "SELECT y FROM t WHERE 1=0", ""},
		{"SELECT y FROM t WHERE y > 18446744073709551615", "SELECT y FROM t WHERE 1=0", ""},
		{"SELECT y+1-1 FROM t", "SELECT y FROM t", "[[18446744073709551615]]"},
		{"SELECT y-1+1 FROM t", "SELECT y FROM t", "[[0]]"},
	} {
		t.Run(tc.q1, func(t *testing.T) {
			pair := frontend.AnalyzePair(dialect.MySQL, tc.q1, tc.q2, s, frontend.AnalyzeOptions{MaxBound: 1})
			if !pair.CanVerify() {
				t.Fatalf("analyze: %+v", pair.BlockingIssues())
			}
			res := smt.NewEngine("z3").VerifyAtBound(context.Background(), smt.VerifyRequest{
				Dialect: dialect.MySQL, Schema: s, Q1: pair.Q1.IR, Q2: pair.Q2.IR, Bound: 1,
				StrictNumeric: true, CheckOverflow: true, Timeout: 5 * time.Second,
			})
			if tc.witness == "" {
				if res.Status != smt.StatusUnsat {
					t.Fatalf("out-of-range value admitted: %+v %+v", res, res.Counterexample)
				}
			} else if res.Status != smt.StatusSat || !res.Counterexample.Q1Overflow || fmt.Sprint(res.Counterexample.Tables[0].Rows) != tc.witness {
				t.Fatalf("expected %s overflow: %+v %+v", tc.witness, res, res.Counterexample)
			}
		})
	}
}
