package smt_test

import (
	"context"
	"math"
	"strings"
	"testing"
	"time"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
	"eql/pkg/ir"
	"eql/pkg/schema"
	"eql/pkg/smt"
)

func scaleRequest(t *testing.T, ddl, a, b string) smt.VerifyRequest {
	t.Helper()
	s, _, err := schema.ParseDDL(dialect.Postgres, ddl)
	if err != nil {
		t.Fatal(err)
	}
	pa := frontend.AnalyzePair(dialect.Postgres, a, b, s, frontend.AnalyzeOptions{MaxBound: 3})
	if !pa.CanVerify() {
		t.Fatal(pa.BlockingIssues())
	}
	return smt.VerifyRequest{Dialect: dialect.Postgres, Schema: s, Q1: pa.Q1.IR, Q2: pa.Q2.IR,
		Bound: 3, UseListSemantics: pa.UseListSemantics, Timeout: 5 * time.Second}
}

func TestPerTableBoundIncludesForeignKeyClosure(t *testing.T) {
	req := scaleRequest(t,
		`CREATE TABLE parent (id SERIAL PRIMARY KEY);
		 CREATE TABLE child (id INT NOT NULL REFERENCES parent(id));`,
		`SELECT count(*) FROM child`, `SELECT count(DISTINCT id) FROM child`)
	eng := smt.NewEngine("")
	for _, tc := range []struct {
		caps map[string]int
		want smt.Status
	}{
		{map[string]int{"PARENT": 0}, smt.StatusUnsat},
		{map[string]int{"child": 1}, smt.StatusUnsat},
		{map[string]int{"child": 2, "parent": 1}, smt.StatusSat},
		{map[string]int{"child": -1}, smt.StatusError},
		{map[string]int{"other": 1}, smt.StatusError},
		{map[string]int{"child": 1, "CHILD": 2}, smt.StatusError},
	} {
		req.TableBounds = tc.caps
		got := eng.VerifyAtBound(context.Background(), req)
		if got.Status != tc.want {
			t.Fatalf("%v: %+v", tc.caps, got)
		}
		if tc.want == smt.StatusSat {
			tables := got.Counterexample.Tables
			if len(tables) != 2 || len(tables[0].Rows) != 2 || len(tables[1].Rows) != 1 {
				t.Fatal(tables)
			}
		}
	}
}

func TestCostGuardBeforeEncoding(t *testing.T) {
	req := scaleRequest(t, `CREATE TABLE t (id int)`,
		`WITH x AS (SELECT a.id FROM t a CROSS JOIN t b) SELECT x.id FROM x CROSS JOIN x y`,
		`SELECT id FROM t`)
	req.Bound = 100
	eng := smt.NewEngine("should-not-run")
	for _, bound := range []int{100, math.MaxInt} {
		req.Bound = bound
		cost, err := smt.EstimateEncodingCost(req)
		if err != nil || cost < smt.DefaultMaxEncodingCost || (bound == math.MaxInt && cost != math.MaxInt64) {
			t.Fatalf("estimate at %d = %d, %v", bound, cost, err)
		}
		got := eng.VerifyAtBound(context.Background(), req)
		if got.Status != smt.StatusUnknown || !strings.Contains(got.ErrMsg, "budget") || got.EncodingCost != cost {
			t.Fatal(got)
		}
	}
	req.TableBounds = map[string]int{"T": 1}
	req.MaxEncodingCost = 1
	if got := eng.VerifyAtBound(context.Background(), req); got.Status != smt.StatusUnknown || got.EncodingCost >= smt.DefaultMaxEncodingCost {
		t.Fatal(got)
	}
	req.MaxEncodingCost = 0
	if got := smt.NewEngine("").VerifyAtBound(context.Background(), req); got.Status != smt.StatusUnsat {
		t.Fatal(got)
	}
}

func TestEstimateIndependentArrayBounds(t *testing.T) {
	req := scaleRequest(t, `CREATE TABLE t (id int)`,
		`SELECT id FROM unnest($1::int[]) u(id)`, `SELECT 1`)
	req.ArrayBound = 2
	small, err := smt.EstimateEncodingCost(req)
	if err != nil || small >= smt.DefaultMaxEncodingCost {
		t.Fatalf("small array: cost=%d err=%v", small, err)
	}
	size := 1000
	req.Parameters = &smt.ParameterDomain{Inputs: map[string]smt.Parameter{
		"$1": {ParamRef: ir.ParamRef{Name: "$1", IsArray: true, Type: schema.TypeInt}, MaxLength: &size},
	}}
	got := smt.NewEngine("should-not-run").VerifyAtBound(context.Background(), req)
	if got.Status != smt.StatusUnknown || got.EncodingCost < smt.DefaultMaxEncodingCost {
		t.Fatal(got)
	}
}
