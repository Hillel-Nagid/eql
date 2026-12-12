package checker

import (
	"context"
	"encoding/json"
	"testing"

	"eql/pkg/dialect"
)

func optionalFilter() FamilyRequest {
	return FamilyRequest{
		Request:  Request{DDL: familyDDL, MaxBound: 1},
		Original: "SELECT id FROM t WHERE sqlc.narg(c) IS NULL OR color = sqlc.narg(c)",
		Variants: []Variant{
			{Name: "all", SQL: "SELECT id FROM t", When: Condition{Param: "c", Op: "is_null"}},
			{Name: "filter", SQL: "SELECT id FROM t WHERE color = $1", Bindings: map[string]string{"$1": "c"}, When: Condition{Param: "c", Op: "is_not_null"}},
		},
	}
}

func TestFamilyChecksEachActiveRewrite(t *testing.T) {
	skipIfNoZ3(t)
	req := optionalFilter()
	out := CheckFamily(context.Background(), req)
	if out.Verdict != VerdictEquivalentBounded || !out.Coverage.Proven || !out.Disjointness.Proven || len(out.Variants) != 2 {
		t.Fatalf("%+v", out)
	}
	req.Variants[1].SQL = "SELECT id FROM t WHERE color <> $1"
	out = CheckFamily(context.Background(), req)
	if out.Verdict != VerdictNotEquivalent || out.Variants[1].Result.Counterexample.Params["c"] == nil {
		t.Fatalf("expected concrete non-null witness in original binding names: %+v", out)
	}
}

func TestFamilyDetectsGapsAndOverlaps(t *testing.T) {
	skipIfNoZ3(t)
	req := optionalFilter()
	req.Variants[0].When = Condition{Param: "c", Op: "=", Value: "red"}
	req.Variants[1].When = Condition{Not: &req.Variants[0].When}
	out := CheckFamily(context.Background(), req)
	if x, ok := out.Coverage.Witness["c"]; out.Verdict != VerdictInvalidQuery || !ok || x != nil || !out.Disjointness.Proven {
		t.Fatalf("expected SQL UNKNOWN to leave a gap: %+v", out)
	}
	req.Variants[1].When = Condition{Op: "always"}
	out = CheckFamily(context.Background(), req)
	if out.Verdict != VerdictInvalidQuery || !out.Coverage.Proven || out.Disjointness.Witness["c"] != "red" {
		t.Fatalf("expected overlap on red: %+v", out)
	}
	req.ParameterContract = &ParameterContract{Parameters: map[string]ParameterSpec{"c": {Nullable: new(false)}}}
	req.Variants[0].When = Condition{Param: "c", Op: "is_null"}
	out = CheckFamily(context.Background(), req)
	if out.Verdict != VerdictInvalidQuery || out.Variants[0].Result.Verdict != VerdictInvalidQuery {
		t.Fatalf("unreachable variant accepted: %+v", out)
	}
}

func TestFamilyDispatchJSON(t *testing.T) {
	skipIfNoZ3(t)
	var req FamilyRequest
	err := json.Unmarshal([]byte(`{
	  "ddl":"CREATE TABLE t (id INT PRIMARY KEY);","max_bound":1,
	  "q1":"SELECT id FROM t WHERE :ids::int[] IS NULL OR id = ANY(:ids::int[])",
	  "parameter_contract":{"parameters":{"ids":{"type":"int[]","max_length":4,"element_nullable":false}}},
	  "variants":[
	    {"name":"null","when":{"param":"ids","op":"is_null"},"sql":"SELECT id FROM t"},
	    {"name":"none","when":{"param":"ids","op":"empty"},"sql":"SELECT id FROM t WHERE FALSE"},
	    {"name":"filter","when":{"all":[{"param":"ids","op":"nonempty"},{"param":"ids","op":"length_lte","value":4}]},
	      "sql":"SELECT id FROM t WHERE id = ANY(sqlc.arg(keys)::int[])","bindings":{"keys":"ids"}}
	  ]
	}`), &req)
	if err != nil {
		t.Fatal(err)
	}
	out := CheckFamily(context.Background(), req)
	if out.Verdict != VerdictEquivalentBounded || out.ArrayBounds["ids"] != 4 {
		t.Fatalf("%+v", out)
	}
	req.Variants[2].When.All[1].Value = 3
	if out = CheckFamily(context.Background(), req); out.Verdict != VerdictInvalidQuery || len(out.Coverage.Witness["ids"].([]any)) != 4 {
		t.Fatalf("%+v", out)
	}
}

func TestFamilySwappedPositionalBindings(t *testing.T) {
	skipIfNoZ3(t)
	req := FamilyRequest{
		Request: Request{Dialect: dialect.MySQL, DDL: familyDDL, MaxBound: 1, Q1: "SELECT id FROM t WHERE id = ? AND color = ?"},
		Variants: []Variant{{
			Name: "reverse", SQL: "SELECT id FROM t WHERE color = ? AND id = ?", When: Condition{Op: "always"},
			Bindings: map[string]string{"$1": "$2", "$2": "$1"},
		}},
	}
	out := CheckFamily(context.Background(), req)
	if out.Verdict != VerdictEquivalentBounded {
		t.Fatalf("%+v", out)
	}
	req.Variants[0].Bindings["$1"] = "$3"
	if out = CheckFamily(context.Background(), req); out.Verdict != VerdictInvalidQuery {
		t.Fatalf("typo in remap accepted: %+v", out)
	}
}

func TestFamilyNoSolverIsInconclusive(t *testing.T) {
	req := optionalFilter()
	req.Z3Binary = "/missing-compiler"
	for _, req.StaticOnly = range []bool{true, false} {
		out := CheckFamily(context.Background(), req)
		if out.Verdict != VerdictUnknown || out.Coverage.Proven || out.Disjointness.Proven {
			t.Fatalf("%+v", out)
		}
	}
}
