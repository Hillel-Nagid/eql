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
