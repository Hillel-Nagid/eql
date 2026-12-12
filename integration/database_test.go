package integration_test

import (
	"context"
	"crypto/rand"
	"database/sql"
	"encoding/hex"
	"encoding/json"
	"os"
	"slices"
	"strings"
	"testing"
	"time"

	_ "github.com/go-sql-driver/mysql"
	_ "github.com/jackc/pgx/v5/stdlib"

	"eql/pkg/dialect"
)

// Use only dedicated test servers. Pin the connection: search_path and USE are
// session-local, and no fixture statement should ever run in the DSN's schema.
func isolatedDB(t *testing.T, d dialect.Dialect) *sql.Conn {
	t.Helper()
	env, driver := "EQL_TEST_POSTGRES_DSN", "pgx"
	versionSQL, prefix := "SHOW server_version", "18."
	if d == dialect.MySQL {
		env, driver = "EQL_TEST_MYSQL_DSN", "mysql"
		versionSQL, prefix = "SELECT VERSION()", "8.0."
	}
	dsn := os.Getenv(env)
	if dsn == "" {
		t.Skipf("set %s to opt in with a disposable test server", env)
	}
	db, err := sql.Open(driver, dsn)
	if err != nil {
		t.Fatalf("could not open %s", env)
	}
	t.Cleanup(func() { db.Close() })
	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()
	conn, err := db.Conn(ctx)
	if err != nil {
		t.Fatalf("could not connect using %s: %v", env, err)
	}
	t.Cleanup(func() { conn.Close() })
	var version string
	if err := conn.QueryRowContext(ctx, versionSQL).Scan(&version); err != nil {
		t.Fatal(err)
	}
	if !strings.HasPrefix(version, prefix) {
		t.Fatalf("expected %s %sx, got %q", d, prefix, version)
	}
	t.Logf("testing %s %s", d, version)

	var suffix [12]byte
	rand.Read(suffix[:])
	name := "eql_test_" + hex.EncodeToString(suffix[:])
	use, drop := "SET search_path TO "+name, "DROP SCHEMA "+name+" CASCADE"
	if d == dialect.MySQL {
		use, drop = "USE "+name, "DROP DATABASE "+name
	}
	exec(t, conn, "CREATE SCHEMA "+name)
	t.Cleanup(func() {
		// Even if a failed query disconnected the pinned session, clean up
		// by the exact name we created on a fresh connection.
		ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
		defer cancel()
		if _, err := db.ExecContext(ctx, drop); err != nil {
			t.Errorf("%s: %v", drop, err)
		}
	})
	exec(t, conn, use)
	return conn
}

func exec(t *testing.T, conn *sql.Conn, stmt string) {
	t.Helper()
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()
	if _, err := conn.ExecContext(ctx, stmt); err != nil {
		t.Fatalf("%s: %v", stmt, err)
	}
}

// Keep this oracle independent of the checker and the live validator. Encode
// cells as nullable strings to preserve column boundaries and distinguish NULL
// from "NULL". Sorting bags (not deduplicating them) preserves multiplicity.
func query(t *testing.T, conn *sql.Conn, stmt string, ordered bool) ([]string, error) {
	t.Helper()
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()
	rows, err := conn.QueryContext(ctx, stmt)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	cols, err := rows.Columns()
	if err != nil {
		t.Fatal(err)
	}
	cells := make([]*string, len(cols))
	dest := make([]any, len(cols))
	for i := range cells {
		dest[i] = &cells[i]
	}
	var result []string
	for rows.Next() {
		if err := rows.Scan(dest...); err != nil {
			t.Fatalf("%s: %v", stmt, err)
		}
		row, err := json.Marshal(cells)
		if err != nil {
			t.Fatal(err)
		}
		result = append(result, string(row))
	}
	if err := rows.Err(); err != nil {
		return nil, err
	}
	if !ordered {
		slices.Sort(result)
	}
	return result, nil
}
