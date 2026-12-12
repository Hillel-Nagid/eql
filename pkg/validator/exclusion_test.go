package validator_test

import (
	"context"
	"os/exec"
	"reflect"
	"testing"
	"time"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
	"eql/pkg/schema"
	"eql/pkg/smt"
)

func TestRefinementMatchesParameters(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil {
		t.Skip("z3 unavailable")
	}
	s, _, err := schema.ParseDDL(dialect.Postgres, `CREATE TABLE t(id int PRIMARY KEY CHECK (id = 1))`)
	if err != nil {
		t.Fatal(err)
	}
	for _, predicate := range []string{`$1::int IN (1, 2)`, `id = ANY($1::int[]) OR 2 = ANY($1::int[])`} {
		pa := frontend.AnalyzePair(dialect.Postgres, `SELECT id FROM t WHERE `+predicate, `SELECT id FROM t WHERE false`, s, frontend.AnalyzeOptions{})
		if pa.Q1.IR == nil || pa.Q2.IR == nil {
			t.Fatal(pa.Issues)
		}
		eng := smt.NewEngine("")
		req := smt.VerifyRequest{Dialect: dialect.Postgres, Schema: s, Q1: pa.Q1.IR, Q2: pa.Q2.IR, Bound: 1, ArrayBound: 1, Timeout: 5 * time.Second}
		var prev *smt.Counterexample
		for range 2 {
			out := eng.VerifyAtBound(context.Background(), req)
			ce := out.Counterexample
			if out.Status != smt.StatusSat || len(ce.Params) != 1 {
				t.Fatalf("%s: expected another assignment, got %+v", predicate, out)
			}
			if prev != nil && (!reflect.DeepEqual(prev.Tables, ce.Tables) || reflect.DeepEqual(prev.Params, ce.Params)) {
				t.Fatalf("wanted same database with different parameters: %+v, %+v", prev, ce)
			}
			req.ExcludedModels = append(req.ExcludedModels, smt.ExcludedDB{Tables: ce.Tables, Params: ce.Params})
			prev = ce
		}
		if out := eng.VerifyAtBound(context.Background(), req); out.Status != smt.StatusUnsat {
			t.Fatalf("%s: expected both assignments excluded, got %+v", predicate, out)
		}
		req.ExcludedModels[0].Params = nil
		if out := eng.VerifyAtBound(context.Background(), req); out.Status != smt.StatusError {
			t.Fatal("accepted partial assignment")
		}
	}
}
