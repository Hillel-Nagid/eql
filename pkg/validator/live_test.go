package validator

import (
	"context"
	"errors"
	"os"
	"reflect"
	"testing"
	"time"

	"eql/pkg/dialect"
	"eql/pkg/schema"
	"eql/pkg/smt"
)

func TestTypedComparison(t *testing.T) {
	for _, pair := range [][2][]any{
		{{nil}, {"NULL"}},
		{{[]byte("abc")}, {"abc"}},
		{{int64(1)}, {"1"}},
		{{"a, b", "c"}, {"a", "b, c"}},
		{{[]byte{0xff}}, {[]byte{0xfe}}},
	} {
		for _, ordered := range []bool{true, false} {
			if !CompareOutcomes([][]any{pair[0]}, nil, [][]any{pair[1]}, nil, ordered).Confirmed {
				t.Fatalf("collision: %#v", pair)
			}
		}
	}
	if out := CompareOutcomes(nil, errors.New("first"), nil, errors.New("second"), false); !out.Inconclusive || out.Confirmed {
		t.Fatal(out)
	}
}

func TestBindPair(t *testing.T) {
	p, err := BindPair(dialect.Postgres, `SELECT $4::int, sqlc.narg(k)::int, :k::int, '$1', $$:k$$, 2 IN (sqlc.slice('ids'))`, `SELECT $4::int`, map[string]any{"k": nil, "$4": int64(8), "ids": []any{2, 3}}, true)
	if err != nil || p[0].SQL != `SELECT $1::int, $2::int, $2::int, '$1', $$:k$$, 2 IN ($3, $4)` || !reflect.DeepEqual(p[0].Args, []any{int64(8), nil, 2, 3}) {
		t.Fatalf("%+v: %v", p, err)
	}
	p, err = BindPair(dialect.MySQL, `SELECT :x, ?, '?' IN (sqlc.slice('ids')), sqlc.arg(x) /* ? */`, `SELECT :x`, map[string]any{"x": "quoted'", "$2": 3, "ids": []any{1, 2}}, true)
	if err != nil || !reflect.DeepEqual(p[0].Args, []any{"quoted'", 3, 1, 2, "quoted'"}) {
		t.Fatalf("%+v: %v", p, err)
	}
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		for _, q := range []string{`SELECT :missing`, `SELECT * FROM ext.t`, `SELECT 1; SELECT 2`, `DELETE FROM t`} {
			if _, err := BindPair(d, q, `SELECT 1`, nil, true); err == nil {
				t.Fatalf("accepted %s %s", d, q)
			}
		}
		for _, ddl := range []string{`CREATE TABLE t(x int); COMMIT`, `CREATE TABLE other.t(x int)`, `CREATE TABLE t(x int); DROP TABLE t`, `CREATE TABLE t(x int); USE other`, `CREATE TABLE t AS SELECT 1`} {
			if _, err := fixtureDDL(d, ddl); err == nil {
				t.Fatalf("accepted %s %s", d, ddl)
			}
		}
	}
}

func TestLiveReplay(t *testing.T) {
	for d, env := range map[dialect.Dialect]string{dialect.Postgres: "EQL_TEST_POSTGRES_DSN", dialect.MySQL: "EQL_TEST_MYSQL_DSN"} {
		t.Run(string(d), func(t *testing.T) {
			dsn := os.Getenv(env)
			if dsn == "" {
				t.Skip("requires " + env)
			}
			ctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
			defer cancel()
			v := NewSQLValidator(dsn)
			ddl := `CREATE TABLE t(id INT PRIMARY KEY, note VARCHAR(30), amt DECIMAL(8,2)); CREATE TABLE u(i int);`
			s, _, err := schema.ParseDDL(d, ddl)
			if err != nil {
				t.Fatal(err)
			}
			ce := &smt.Counterexample{Tables: []smt.CounterexampleTable{{Table: "t", Columns: []string{"id", "note", "amt"}, Rows: [][]any{{int64(1), `a\'b`, 1.23}, {int64(2), "NULL", nil}}}}, Params: map[string]any{"ids": []any{int64(1)}, "note": `a\'b`}}
			q1, q2 := `SELECT note FROM t WHERE id IN (sqlc.slice('ids')) AND note = :note`, `SELECT note FROM t WHERE false`
			out, err := ValidateCandidate(ctx, v, d, ddl, s, q1, q2, ce, false)
			if err != nil || !out.Confirmed || len(out.Q1Rows) != 1 || out.Q1Rows[0][0].(Cell).Value != `a\'b` {
				t.Fatalf("got %+v, err %v", out, err)
			}
			minimized, changed, err := Minimize(ctx, v, d, ddl, s, q1, q2, ce, false)
			if err != nil || !changed || len(minimized.Tables[0].Rows) != 1 || !reflect.DeepEqual(minimized.Params, ce.Params) {
				t.Fatalf("got %+v, err %v", minimized, err)
			}
			ce.Params = nil
			out, err = ValidateCandidate(ctx, v, d, ddl, s, `SELECT missing FROM t`, q2, ce, false)
			if err == nil || !out.Inconclusive {
				t.Fatalf("setup failure %+v: %v", out, err)
			}
			if d == dialect.Postgres {
				ce.Params = map[string]any{"arr": []any{int64(1), nil}}
				out, err = ValidateCandidate(ctx, v, d, ddl, s, `SELECT note FROM t WHERE id = ANY(sqlc.arg(arr)::int[])`, q2, ce, false)
				if err != nil || !out.Confirmed || len(out.Q1Rows) != 1 {
					t.Fatalf("array %+v: %v", out, err)
				}
				ce.Params = nil
				out, err = ValidateCandidate(ctx, v, d, ddl, s, `SELECT 1/0`, `SELECT 2/0`, ce, false)
				if err != nil || !out.Inconclusive || out.Confirmed {
					t.Fatalf("both failed %+v: %v", out, err)
				}
				out, err = ValidateCandidate(ctx, v, d, ddl, s, `SELECT 1/0`, `SELECT 2`, ce, false)
				if err != nil || !out.Confirmed {
					t.Fatalf("asymmetric %+v: %v", out, err)
				}
			}
			ce.Tables[0].Rows[0][2] = 1.234
			out, err = ValidateCandidate(ctx, v, d, ddl, s, q2, q2, ce, false)
			if err == nil || !out.Inconclusive {
				t.Fatalf("rounded fixture %+v: %v", out, err)
			}
		})
	}
}
