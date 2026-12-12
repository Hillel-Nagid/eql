package checker

import (
	"context"
	"encoding/json"
	"reflect"
	"strings"
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/schema"
	"eql/pkg/smt"
	"eql/pkg/validator"
)

func TestExplanationClauseLocations(t *testing.T) {
	sql := "/* JOIN /* ON */ WHERE */ SELECT 'WHERE', $$JOIN$$, \"HAVING\"\nFROM t -- JOIN\n  WHERE id > :id"
	want := []smt.ClauseLocation{{Query: "q2", Clause: "WHERE", Line: 3, Column: 3}}
	got := clauseLocations(dialect.Postgres, sql, "q2", "missing_row")
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("original SQL location: got %+v, want %+v", got, want)
	}
	sql = "SELECT `ORDER`, 'ORDER BY' FROM t # ORDER BY\n/*é*/ ORDER BY k"
	got = clauseLocations(dialect.MySQL, sql, "q1", "order")
	if len(got) != 1 || got[0].Line != 2 || got[0].Column != 7 || got[0].Clause != "ORDER BY" {
		t.Fatalf("bad MySQL clause: %+v", got)
	}
}

type replayCapture struct {
	fixture smt.ReplayFixture
}

func (r *replayCapture) ValidateCandidate(_ context.Context, d dialect.Dialect, ddl string, s *schema.Schema, q1, q2 string, ce *smt.Counterexample, list bool) (validator.Outcome, error) {
	r.fixture = smt.ReplayFixture{Dialect: d, DDL: ddl, Schema: s, Q1: q1, Q2: q2, Params: ce.Params, Tables: ce.Tables, Semantics: "bag"}
	if list {
		r.fixture.Semantics = "list"
	}
	return validator.Outcome{Confirmed: true}, nil
}

func TestExplanationFixtureRoundTrip(t *testing.T) {
	request := Request{
		Dialect: dialect.Postgres, DDL: `CREATE TABLE t (id BIGINT)`,
		Q1:          `SELECT id FROM t WHERE id = ANY($1::bigint[]) ORDER BY id`,
		Q2:          `SELECT id FROM t WHERE id = sqlc.narg(id) ORDER BY id`,
		ValidateDSN: "must-not-serialize",
	}
	const id = int64(9007199254740993)
	ce := &smt.Counterexample{
		Semantics: "list", Tables: []smt.CounterexampleTable{{Table: "t", Columns: []string{"id"}, Rows: [][]any{{id}}}},
		Params: map[string]any{"$1": []any{id, nil}, "id": nil}, Q1Result: smt.QueryOutput{Rows: [][]any{{id}}},
		Explanation: &smt.Explanation{Q1: []smt.RowTrace{{Sources: []smt.RowRef{{Table: "t", Row: 2}}}}},
		Minimized:   true, LiveVerified: true,
	}
	AttachExplanation(ce, request, nil)
	if len(ce.Explanation.Q1) != 0 || len(ce.Explanation.Limitations) == 0 || len(ce.Explanation.Locations) == 0 {
		t.Fatalf("stale or missing minimized explanation: %+v", ce.Explanation)
	}
	data, err := json.Marshal(ce.Fixture)
	if err != nil || strings.Contains(string(data), request.ValidateDSN) {
		t.Fatal("invalid fixture or leaked connection string")
	}
	var fixture smt.ReplayFixture
	if err := json.Unmarshal(data, &fixture); err != nil {
		t.Fatal(err)
	}
	capture := &replayCapture{}
	out, err := Replay(context.Background(), capture, fixture)
	if err != nil || !out.Confirmed {
		t.Fatalf("replay failed: %v, %+v", err, out)
	}
	got, err := json.Marshal(capture.fixture)
	if err != nil || string(data) != string(got) {
		t.Fatalf("replay changed inputs:\n%s\n%s\n%v", data, got, err)
	}
}
