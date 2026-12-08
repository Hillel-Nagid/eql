package validator_test

import (
	"context"
	"errors"
	"testing"

	"sqleql/pkg/dialect"
	"sqleql/pkg/schema"
	"sqleql/pkg/smt"
	"sqleql/pkg/validator"
)

type funcValidator struct {
	fn func(tables []smt.CounterexampleTable) validator.Outcome
}

func (f funcValidator) Validate(_ context.Context, _ dialect.Dialect, _ string, _ *schema.Schema, _, _ string, tables []smt.CounterexampleTable, _ bool) (validator.Outcome, error) {
	return f.fn(tables), nil
}

func TestOrderTablesForInsertRespectsFK(t *testing.T) {
	ddl := `
		CREATE TABLE orgs (id INT PRIMARY KEY);
		CREATE TABLE depts (id INT PRIMARY KEY, org_id INT REFERENCES orgs(id));
		CREATE TABLE emps (id INT PRIMARY KEY, dept_id INT REFERENCES depts(id));
	`
	s, _, err := schema.ParseDDL(dialect.Postgres, ddl)
	if err != nil {
		t.Fatalf("ParseDDL: %v", err)
	}
	in := []smt.CounterexampleTable{
		{Table: "emps", Columns: []string{"id", "dept_id"}},
		{Table: "depts", Columns: []string{"id", "org_id"}},
		{Table: "orgs", Columns: []string{"id"}},
	}
	ordered := validator.OrderTablesForInsert(in, s)
	if len(ordered) != 3 || ordered[0].Table != "orgs" || ordered[1].Table != "depts" || ordered[2].Table != "emps" {
		t.Fatalf("unexpected topological insert order: %+v", ordered)
	}
}

func TestDeltaMinimizationShrinksCounterexample(t *testing.T) {
	// Suppose the bug only requires a row with val == nil (the 2nd row); rows 0 and 2 are noise.
	ce := &smt.Counterexample{
		Bound:     3,
		Semantics: "bag",
		Tables: []smt.CounterexampleTable{{
			Table:   "t",
			Columns: []string{"id", "val"},
			Rows:    [][]any{{int64(1), int64(10)}, {int64(2), nil}, {int64(3), int64(20)}},
		}},
		Q1Result: smt.QueryOutput{Columns: []string{"id"}, Rows: [][]any{{int64(2)}}},
		Q2Result: smt.QueryOutput{Columns: []string{"id"}, Rows: [][]any{}},
	}
	mock := funcValidator{fn: func(tables []smt.CounterexampleTable) validator.Outcome {
		for _, r := range tables[0].Rows {
			if r[1] == nil {
				return validator.Outcome{
					Confirmed:  true,
					Q1Rows:     [][]any{{r[0]}},
					Q2Rows:     [][]any{},
					DiffReason: "NULL row diverges",
				}
			}
		}
		return validator.Outcome{Confirmed: false}
	}}

	minCE, changed, err := validator.Minimize(context.Background(), mock, dialect.Postgres, "", nil, "q1", "q2", ce, false)
	if err != nil {
		t.Fatalf("Minimize: %v", err)
	}
	if !changed || !minCE.Minimized || len(minCE.Tables[0].Rows) != 1 || minCE.Tables[0].Rows[0][0] != int64(2) {
		t.Fatalf("expected 1-row minimized counterexample with id=2, got changed=%v ce=%+v", changed, minCE)
	}
}

func TestCompareOutcomesBagListAndErrors(t *testing.T) {
	// Identical bags in different order -> NOT confirmed under bag semantics, confirmed under list semantics.
	r1 := [][]any{{int64(1)}, {int64(2)}}
	r2 := [][]any{{int64(2)}, {int64(1)}}
	if out := validator.CompareOutcomes(r1, nil, r2, nil, false); out.Confirmed {
		t.Fatalf("expected bag equality, got %+v", out)
	}
	if out := validator.CompareOutcomes(r1, nil, r2, nil, true); !out.Confirmed {
		t.Fatalf("expected list mismatch, got %+v", out)
	}

	// Asymmetric runtime error (e.g. INT4 overflow in Q1 only) -> confirmed!
	if out := validator.CompareOutcomes(nil, errors.New("integer out of range"), r2, nil, false); !out.Confirmed {
		t.Fatalf("expected asymmetric error to be confirmed, got %+v", out)
	}
}
