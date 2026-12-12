package checker

import (
	"context"
	"testing"

	"eql/pkg/dialect"
)

const familyDDL = "CREATE TABLE t (id INT PRIMARY KEY, color TEXT NOT NULL);"

func TestParameterSourceControlsNullability(t *testing.T) {
	skipIfNoZ3(t)
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		req := Request{Dialect: d, DDL: familyDDL, MaxBound: 1,
			Q1: "SELECT id FROM t WHERE sqlc.narg(x) IS NULL OR id = sqlc.arg(x)",
			Q2: "SELECT id FROM t WHERE id = sqlc.arg(x)"}
		res := Check(context.Background(), req)
		if res.Verdict != VerdictNotEquivalent || res.Counterexample == nil {
			t.Fatalf("%s: expected NULL witness, got %+v", d, res)
		}
		if x, ok := res.Counterexample.Params["x"]; !ok || x != nil {
			t.Fatalf("%s: missing NULL witness: %+v", d, res.Counterexample.Params)
		}
		req.ParameterContract = &ParameterContract{Parameters: map[string]ParameterSpec{"x": {Nullable: new(false)}}}
		if res = Check(context.Background(), req); res.Verdict != VerdictEquivalentBounded {
			t.Fatalf("%s: %+v", d, res)
		}
	}
}

func TestParameterContract(t *testing.T) {
	skipIfNoZ3(t)
	req := Request{DDL: familyDDL, MaxBound: 1,
		Q1:       "SELECT id FROM t WHERE id >= :lo AND id <= :hi AND color = :color",
		Q2:       "SELECT id FROM t WHERE id BETWEEN :a AND :b AND color = 'red' AND :a >= 0 AND :b <= 5 AND :a <= :b",
		Bindings: map[string]string{"a": "lo", "b": "hi"},
		ParameterContract: &ParameterContract{
			Parameters: map[string]ParameterSpec{
				"lo": {Min: 0}, "hi": {Max: 5}, "color": {Nullable: new(false), Enum: []any{"red"}},
			},
			Relationships: []Condition{{Param: "lo", Op: "<=", Other: "hi"}},
		},
	}
	if res := Check(context.Background(), req); res.Verdict != VerdictEquivalentBounded {
		t.Fatalf("%+v", res)
	}
	req.ParameterContract.Parameters["color"] = ParameterSpec{Nullable: new(false), Enum: []any{"blue", "red"}}
	if res := Check(context.Background(), req); res.Verdict != VerdictNotEquivalent || res.Counterexample.Params["color"] != "blue" {
		t.Fatalf("%+v", res)
	}
	req.Q2, req.Bindings = req.Q1, nil
	req.ParameterContract.Relationships = append(req.ParameterContract.Relationships, Condition{Param: "lo", Op: ">", Other: "hi"})
	if res := Check(context.Background(), req); res.Verdict != VerdictInvalidQuery {
		t.Fatalf("empty domain reached identity shortcut: %+v", res)
	}
}

func TestIndependentArrayBounds(t *testing.T) {
	skipIfNoZ3(t)
	req := Request{DDL: familyDDL, MaxBound: 1, ArrayBound: 2,
		Q1: "SELECT id FROM t WHERE cardinality(:ids::int[]) > 2", Q2: "SELECT id FROM t WHERE FALSE"}
	if res := Check(context.Background(), req); res.Verdict != VerdictEquivalentBounded || res.ArrayBounds["ids"] != 2 || res.Coverage != "insufficient" {
		t.Fatalf("%+v", res)
	}
	req.ParameterContract = &ParameterContract{Parameters: map[string]ParameterSpec{"ids": {
		MinLength: 4, MaxLength: new(4), ElementNullable: new(false),
	}}}
	res := Check(context.Background(), req)
	if res.Verdict != VerdictNotEquivalent || res.ArrayBounds["ids"] != 4 {
		t.Fatalf("%+v", res)
	}
	values := res.Counterexample.Params["ids"].([]any)
	if len(values) != 4 {
		t.Fatalf("expected length 4, got %v", values)
	}
	for _, x := range values {
		if x == nil {
			t.Fatalf("unexpected NULL element: %v", values)
		}
	}
	req.Q1, req.Q2 = "SELECT cardinality(:ids::int[])", "SELECT 0"
	req.ParameterContract.Parameters["ids"] = ParameterSpec{MaxLength: new(0), Nullable: new(false)}
	if res = Check(context.Background(), req); res.Verdict != VerdictEquivalentBounded {
		t.Fatalf("non-null empty array: %+v", res)
	}
	req.ParameterContract.Parameters["ids"] = ParameterSpec{MaxLength: new(0), Nullable: new(true)}
	if res = Check(context.Background(), req); res.Verdict != VerdictNotEquivalent || res.Counterexample.Params["ids"] != nil {
		t.Fatalf("NULL array: %+v", res)
	}
}

func TestRewriteLimitCannotConstrainSource(t *testing.T) {
	skipIfNoZ3(t)
	req := Request{DDL: familyDDL, MaxBound: 1,
		Q1: "SELECT id FROM t WHERE :n < 0", Q2: "SELECT id FROM t WHERE FALSE LIMIT :n"}
	res := Check(context.Background(), req)
	if res.Verdict != VerdictNotEquivalent || res.Counterexample.Params["n"].(int64) >= 0 {
		t.Fatalf("%+v", res)
	}
}
