package smt_test

import (
	"fmt"
	"testing"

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
