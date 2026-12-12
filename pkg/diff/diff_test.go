package diff

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"strings"
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/smt"
)

func TestInvalidRequest(t *testing.T) {
	for _, r := range []Request{
		{MaxRows: -1}, {MaxBytes: -2}, {TimeoutMS: 300001}, {Semantics: "set"},
		{Profiles: make([]Profile, 101)}, {Tables: []smt.CounterexampleTable{{Table: "t"}}},
		{Profiles: []Profile{{Name: "p"}}, Params: map[string]any{"p": 1}},
	} {
		r.Dialect = dialect.Postgres
		r.DSN = "unused"
		if err := r.normalize(); err == nil {
			t.Fatalf("accepted %+v", r)
		}
	}
}

func TestRun(t *testing.T) {
	for d, env := range map[dialect.Dialect]string{dialect.Postgres: "EQL_TEST_POSTGRES_DSN", dialect.MySQL: "EQL_TEST_MYSQL_DSN"} {
		t.Run(string(d), func(t *testing.T) {
			dsn := os.Getenv(env)
			if dsn == "" {
				t.Skip("requires " + env)
			}
			ctx := context.Background()
			r := Request{Dialect: d, DSN: dsn, Q1: `SELECT 1 UNION ALL SELECT 2`, Q2: `SELECT 2 UNION ALL SELECT 1`}
			out, err := Run(ctx, r)
			if err != nil || !out.Equal || out.Evidence != "snapshot_only" {
				t.Fatalf("bag %+v: %v", out, err)
			}
			r.Semantics = "list"
			out, err = Run(ctx, r)
			if err != nil || out.Equal || out.Profiles[0].Mismatch.Kind != "ordered" {
				t.Fatalf("list %+v: %v", out, err)
			}
			r.MaxRows = 1
			if got, err := Run(ctx, r); err == nil || got.Equal {
				t.Fatalf("row limit %+v: %v", got, err)
			}
			r.MaxRows = 0
			r.MaxBytes = 1
			if got, err := Run(ctx, r); err == nil || got.Equal {
				t.Fatalf("byte limit %+v: %v", got, err)
			}
			r.MaxBytes = 0
			r.Q1 = `SELECT 1 WHERE false`
			r.Q2 = `SELECT '1' WHERE false`
			out, err = Run(ctx, r)
			if err != nil || out.Equal || out.Profiles[0].Mismatch.Kind != "column_types" {
				t.Fatalf("empty schema mismatch %+v: %v", out, err)
			}
			r.Q1 = `SELECT nonexistent_field`
			if got, err := Run(ctx, r); err == nil || got.Equal {
				t.Fatalf("setup failure %+v: %v", got, err)
			}
			r = Request{
				Dialect: d, DSN: dsn,
				DDL: `CREATE TABLE t (n BIGINT, value_txt VARCHAR(12))`,
				Tables: []smt.CounterexampleTable{{Table: "t", Columns: []string{"n", "value_txt"}, Rows: [][]any{
					{int64(9007199254740993), "NULL"}, {int64(9007199254740993), "NULL"}, {int64(1), nil},
				}}},
				Q1: `SELECT n,value_txt FROM t WHERE n = :n`, Q2: `SELECT DISTINCT n,value_txt FROM t WHERE n = sqlc.arg(n)`,
				Profiles: []Profile{
					{Name: "single", Params: map[string]any{"n": int64(1)}},
					{Name: "duplicate", Params: map[string]any{"n": int64(9007199254740993)}},
				},
			}
			out, err = Run(ctx, r)
			if err != nil || out.Equal || !out.Profiles[0].Equal || out.Profiles[1].Equal || out.Evidence != "fixture_only" {
				t.Fatalf("profiles %+v: %v", out, err)
			}
			m := out.Profiles[1].Mismatch
			if m.Q1Count != 2 || m.Q2Count != 1 || m.Q1Row[0].Value != "9007199254740993" || m.Q1Row[1].Null || m.Q1Row[1].Value != "NULL" {
				t.Fatalf("typed mismatch %+v", m)
			}
			raw, err := json.Marshal(out.Replay)
			if err != nil || strings.Contains(string(raw), `"dsn"`) {
				t.Fatalf("replay serialization failed: %v", err)
			}
			var replay Request
			dec := json.NewDecoder(bytes.NewReader(raw))
			dec.UseNumber()
			if err = dec.Decode(&replay); err != nil {
				t.Fatal(err)
			}
			replay.DSN = dsn
			again, err := Run(ctx, replay)
			if err != nil || again.Equal || len(again.Profiles) != 1 || again.Profiles[0].Mismatch.Q1Row[0].Value != "9007199254740993" {
				t.Fatalf("replay %+v: %v", again, err)
			}
		})
	}
}
