package plan

import (
	"context"
	"encoding/json"
	"errors"
	"math"
	"reflect"
	"strings"
	"testing"
	"time"

	"eql/pkg/dialect"
)

func TestProfileBinding(t *testing.T) {
	for _, tc := range []struct {
		d     dialect.Dialect
		input string
		args  []any
	}{
		{dialect.Postgres, `SELECT :label, sqlc.arg(n), :label, $1, '$4' /* $7 */`, []any{true, "it's a ? $1", int64(9007199254740993)}},
		{dialect.MySQL, `SELECT :label, ?, :label, sqlc.arg(n), '?' /* ? */`, []any{"it's a ? $1", true, "it's a ? $1", int64(9007199254740993)}},
	} {
		var p Profile
		if err := json.Unmarshal([]byte(`{"name":"hot","params":{
			"label":{"type":"string","value":"it's a ? $1"},
			"n":{"type":"bigint","value":9007199254740993},
			"$1":{"type":"bool","value":true}}}`), &p); err != nil {
			t.Fatal(err)
		}
		if tc.d == dialect.MySQL {
			p.Params["$2"] = p.Params["$1"]
			delete(p.Params, "$1")
		}
		q, err := prepare(tc.d, tc.input)
		if err != nil {
			t.Fatal(err)
		}
		args, err := q.args(p)
		if err != nil || !reflect.DeepEqual(args, tc.args) || strings.Contains(q.sql, "it's") {
			t.Errorf("incorrect binding %s: %v, %v", q.sql, args, err)
		}
	}
	q, err := prepare(dialect.Postgres, `SELECT $1, $$ $4 $$`)
	if err != nil || len(q.params) != 1 {
		t.Fatalf("miscounted dollar-quoted literal: %+v, %v", q, err)
	}
}

func TestParamTypes(t *testing.T) {
	for _, tc := range []struct {
		kind, value string
		want        any
	}{
		{"date", `"2026-04-01"`, time.Date(2026, 4, 1, 0, 0, 0, 0, time.UTC)},
		{"timestamp", `"2026-04-01T01:00:00+01:00"`, time.Date(2026, 4, 1, 0, 0, 0, 0, time.UTC)},
		{"double", "0.05", 0.05},
		{"int", "null", nil},
	} {
		v, err := (Param{tc.kind, json.RawMessage(tc.value)}).bind()
		if err != nil || !reflect.DeepEqual(v, tc.want) {
			t.Errorf("%s: %v, %v", tc.kind, v, err)
		}
	}
	for _, p := range []Param{
		{"int", nil}, {"int", json.RawMessage("1.5")}, {"int", json.RawMessage("9223372036854775808")},
		{"unknown", json.RawMessage("null")}, {"float", json.RawMessage("1e500")},
		{"bool", json.RawMessage(`"true"`)}, {"date", json.RawMessage(`"2026-02-30"`)},
	} {
		if _, err := p.bind(); err == nil {
			t.Errorf("accepted invalid parameter: %v", p)
		}
	}
}

func TestRequestValidation(t *testing.T) {
	normal := Request{Dialect: dialect.Postgres, DSN: "unused", Q1: "SELECT 1", Q2: "SELECT 2"}
	_, profiles, err := normal.validate()
	if err != nil || len(profiles) != 1 || profiles[0].name != "default" || normal.Analyze {
		t.Fatalf("bad defaults: %+v, %v", normal, err)
	}
	for _, change := range []func(*Request){
		func(r *Request) { r.DSN = "" },
		func(r *Request) { r.Dialect = "" },
		func(r *Request) { r.TimeoutMS = -1 },
		func(r *Request) { r.Thresholds.MaxCostRatio = math.Inf(1) },
		func(r *Request) { r.Thresholds.MaxTimeRatio = 0.9 },
		func(r *Request) { r.Profiles = []Profile{{Name: "same"}, {Name: "same"}} },
		func(r *Request) { r.Q1 = "SELECT $2" },
		func(r *Request) { r.Q2 = "SELECT $1" },
		func(r *Request) { r.Q2 = "SELECT sqlc.slice(ids)" },
		func(r *Request) { r.Dialect = dialect.MySQL; r.Q1 = "SELECT /*!80000 1 */" },
		func(r *Request) { r.Dialect = dialect.MySQL; r.Q1 = "SELECT /*+ SET_VAR(foo=1) */ 1" },
		func(r *Request) {
			r.Profiles = []Profile{{"x", map[string]Param{"x": {"int", json.RawMessage("null")}}}}
			r.Q1 = "SELECT sqlc.arg(x)"
		},
		func(r *Request) {
			r.Profiles = []Profile{{"x", map[string]Param{"unused": {"int", json.RawMessage("42")}}}}
		},
	} {
		r := normal
		change(&r)
		if _, _, err := r.validate(); err == nil {
			t.Errorf("accepted invalid request: %+v", r)
		}
	}
}

func TestScope(t *testing.T) {
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		if err := checkScope(d, "SELECT lower(v) FROM active.items", "active"); err != nil {
			t.Fatalf("%s: %v", d, err)
		}
		for _, q := range []string{
			"SELECT x FROM otherdb.items",
			"SELECT x FROM (SELECT otherdb.lower(v) AS x FROM items) a",
		} {
			if err := checkScope(d, q, "active"); err == nil {
				t.Errorf("%s accepted out-of-scope query %s", d, q)
			}
		}
	}
}

func TestErrorsDoNotExposeValues(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	err := dbError(ctx, "explain", errors.New("sensitive"))
	if !errors.Is(err, context.Canceled) {
		t.Fatal(err)
	}
	err = dbError(t.Context(), "explain", errors.New("sensitive"))
	if strings.Contains(err.Error(), "sensitive") {
		t.Fatal(err)
	}
}

func TestPostgresPlan(t *testing.T) {
	raw := []byte(`[{"Execution Time":0.345,"Plan":{"Node Type":"Sort","Total Cost":71.1,
		"Plan Rows":100,"Actual Rows":40,"Shared Hit Blocks":4,"Temp Written Blocks":3,
		"Plans":[{"Node Type":"Seq Scan","Relation Name":"a","Shared Hit Blocks":4},
		{"Node Type":"Index Scan","Index Name":"b_pkey"}]}}]`)
	m, err := postgresPlan(raw, true)
	if err != nil || *m.Cost != 71.1 || *m.EstimatedRows != 100 || *m.ExecutionMS != 0.345 ||
		*m.ActualRows != 40 || m.Buffers.SharedHit != 4 || m.Buffers.TempWritten != 3 ||
		m.Sorts != 1 || m.FullScans[0] != "a" || m.Indexes[0] != "b_pkey" {
		t.Fatalf("%+v, %v", m, err)
	}
	if _, err := postgresPlan([]byte(`[{"Plan":{}}]`), false); err == nil {
		t.Fatal("accepted malformed PostgreSQL plan")
	}
}

func TestMySQLPlan(t *testing.T) {
	raw := []byte(`{"query_block":{"cost_info":{"query_cost":"97.12"},
	"ordering_operation":{"using_filesort":true,"using_temporary_table":true,
	"nested_loop":[{"table":{"table_name":"a","access_type":"ALL","rows_produced_per_join":3}},
	{"table":{"table_name":"b","key":"PRIMARY","access_type":"eq_ref","rows_produced_per_join":9,
	"attached_subqueries":[{"query_block":{"table":{"table_name":"z","rows_produced_per_join":73}}}]}}]}}}`)
	m, err := mysqlPlan(raw)
	if err != nil || *m.Cost != 97.12 || *m.EstimatedRows != 9 || m.Sorts != 1 ||
		m.TempTables != 1 || m.Indexes[0] != "b.PRIMARY" || m.FullScans[0] != "a" {
		t.Fatalf("%+v, %v", m, err)
	}
	if err := m.mysqlAnalyze(`-> Sort: x (actual time=0.093..0.101 rows=9 loops=1)
  -> Table scan on a (actual time=0.001..0.005 rows=3 loops=1)`); err != nil ||
		*m.ExecutionMS != 0.101 || *m.ActualRows != 9 {
		t.Fatalf("%+v, %v", m, err)
	}
	if err := m.mysqlAnalyze("-> (never executed)"); err == nil {
		t.Fatal("accepted unavailable MySQL timing")
	}
	if _, err := mysqlPlan([]byte(`{"query_block":{"cost_info":{"query_cost":"NaN"}}}`)); err == nil {
		t.Fatal("accepted invalid MySQL cost")
	}
}

func TestThresholds(t *testing.T) {
	tol := Thresholds{1.1, 1.2}
	old := Metrics{Cost: new(10.0), ExecutionMS: new(10.0)}
	atLimit := Metrics{Cost: new(11.0), ExecutionMS: new(12.0)}
	if c := compare("x", old, atLimit, tol, true); c.Regressed || *c.CostRatio != 1.1 || *c.TimeRatio != 1.2 {
		t.Fatalf("inclusive boundary failed: %+v", c)
	}
	slow := Metrics{Cost: new(9.0), ExecutionMS: new(12.1)}
	if c := compare("x", old, slow, tol, true); !c.Regressed || c.Feedback[0].Code != "TIME_REGRESSION" {
		t.Fatalf("missed regression: %+v", c)
	}
	if c := compare("x", old, slow, tol, false); c.Regressed || c.TimeRatio != nil {
		t.Fatalf("used disabled timing: %+v", c)
	}
	zero := Metrics{Cost: new(0.0)}
	if c := compare("x", zero, slow, tol, false); !c.Regressed || c.CostRatio != nil || c.Feedback[0].Code != "COST_REGRESSION" {
		t.Fatalf("zero baseline: %+v", c)
	}
	if c := compare("x", Metrics{}, slow, tol, false); c.Regressed || c.CostRatio != nil || c.Feedback[0].Code != "COST_UNAVAILABLE" {
		t.Fatalf("missing estimate: %+v", c)
	}
}
