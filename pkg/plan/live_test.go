package plan

import (
	"database/sql"
	"encoding/json"
	"fmt"
	"os"
	"strings"
	"testing"
	"time"

	"eql/pkg/dialect"
)

// Opt-in tests require a disposable database with fixture DDL privileges.
// No existing tables are written, analyzed, dropped or queried for their data.
func TestLive(t *testing.T) {
	for _, tc := range []struct {
		d      dialect.Dialect
		env    string
		driver string
	}{
		{dialect.Postgres, "EQL_PLAN_POSTGRES_DSN", "pgx"},
		{dialect.MySQL, "EQL_PLAN_MYSQL_DSN", "mysql"},
	} {
		t.Run(string(tc.d), func(t *testing.T) {
			dsn := os.Getenv(tc.env)
			if dsn == "" {
				t.Skip("set " + tc.env + " to run")
			}
			db, err := sql.Open(tc.driver, dsn)
			if err != nil {
				t.Fatal(err)
			}
			defer db.Close()
			table := fmt.Sprintf("eql_plan_%d", time.Now().UnixNano())
			if _, err := db.Exec("CREATE TABLE " + table + " (id INT PRIMARY KEY, v INT NOT NULL)"); err != nil {
				t.Fatal(err)
			}
			defer func() {
				if _, err := db.Exec("DROP TABLE " + table); err != nil {
					t.Error(err)
				}
			}()
			rows := make([]string, 256)
			for i := range rows {
				rows[i] = fmt.Sprintf("(%d,%d)", i+1, 256-i)
			}
			if _, err := db.Exec("INSERT INTO " + table + " VALUES " + strings.Join(rows, ",")); err != nil {
				t.Fatal(err)
			}
			r := Request{
				Dialect: tc.d, DSN: dsn,
				Q1: "SELECT v FROM " + table + " WHERE id <= :k",
				Q2: "SELECT v FROM " + table + " WHERE id + 0 <= sqlc.arg(k)",
				Profiles: []Profile{
					{"small", map[string]Param{"k": {"int", json.RawMessage("2")}}},
					{"large", map[string]Param{"k": {"bigint", json.RawMessage("200")}}},
				},
			}
			for _, analyze := range []bool{false, true} {
				r.Analyze = analyze
				res, err := Run(t.Context(), r)
				if err != nil {
					t.Fatal(err)
				}
				if len(res.Profiles) != 2 || res.ServerVersion == "" || res.Snapshot == "" {
					t.Fatalf("missing comparison metadata: %+v", res)
				}
				t.Logf("server=%s analyze=%t", res.ServerVersion, analyze)
				for i, c := range res.Profiles {
					for _, m := range []Metrics{c.Q1, c.Q2} {
						if m.Cost == nil || m.EstimatedRows == nil || len(m.Operators) == 0 {
							t.Fatalf("missing estimates: %+v", m)
						}
						if analyze {
							if m.ExecutionMS == nil || m.ActualRows == nil || *m.ActualRows != []float64{2, 200}[i] {
								t.Fatalf("missing or incorrect measurements: %+v", m)
							}
							if tc.d == dialect.Postgres && m.Buffers == nil {
								t.Fatal("missing PostgreSQL buffer metrics")
							}
						} else if m.ExecutionMS != nil || m.Buffers != nil || m.ActualRows != nil {
							t.Fatal("default mode must only collect estimates")
						}
					}
				}
			}
			r.Profiles = nil
			r.Q1 = "SELECT v FROM " + table
			for _, invalid := range []string{
				"DELETE FROM " + table,
				r.Q1 + "; " + r.Q1,
				r.Q1 + " FOR UPDATE",
				"SELECT sleep(0)",
			} {
				r.Q2 = invalid
				if _, err := Run(t.Context(), r); err == nil || !strings.Contains(err.Error(), "q2:") {
					t.Errorf("expected q2 validation error for %s, got %v", invalid, err)
				}
			}
			if tc.d == dialect.MySQL {
				other := table + "_nontransactional"
				if _, err := db.Exec("CREATE TABLE " + other + " (v INT) ENGINE=MEMORY"); err != nil {
					t.Fatal(err)
				}
				defer func() {
					if _, err := db.Exec("DROP TABLE " + other); err != nil {
						t.Error(err)
					}
				}()
				r.Q2 = "SELECT v FROM " + other
				if _, err := Run(t.Context(), r); err == nil || !strings.Contains(err.Error(), "InnoDB") {
					t.Fatalf("expected snapshot guard, got %v", err)
				}
			}
			tx, _, err := begin(t.Context(), db, r)
			if err != nil {
				t.Fatal(err)
			}
			defer tx.Rollback()
			var n int
			count := "SELECT COUNT(*) FROM " + table
			if err := tx.QueryRow(count).Scan(&n); err != nil || n != 256 {
				t.Fatalf("initial count: %d, %v", n, err)
			}
			if _, err := db.Exec("INSERT INTO " + table + " VALUES (257,0)"); err != nil {
				t.Fatal(err)
			}
			if err := tx.QueryRow(count).Scan(&n); err != nil || n != 256 {
				t.Fatalf("snapshot changed: %d, %v", n, err)
			}
			if _, err := tx.ExecContext(t.Context(), "INSERT INTO "+table+" VALUES (258,0)"); err == nil {
				t.Fatal("plan transaction permitted writes")
			}
		})
	}
}
