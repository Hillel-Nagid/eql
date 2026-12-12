package smt_test

import (
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/smt"
)

func TestDistinctOn(t *testing.T) {
	const ddl = `CREATE TABLE t (id INT PRIMARY KEY, g INT, v INT)`
	const q = `SELECT DISTINCT ON (g) id FROM t ORDER BY g, v DESC NULLS LAST, id LIMIT 2`
	const rewrite = `SELECT id FROM (
		SELECT id, g, ROW_NUMBER() OVER (PARTITION BY g ORDER BY v DESC NULLS LAST, id) AS rn FROM t
	) r WHERE rn = 1 ORDER BY g LIMIT 2`
	if result := runVerify(t, dialect.Postgres, ddl, q, rewrite, 3); result.Status != smt.StatusUnsat {
		t.Fatalf("expected DISTINCT ON == row number filter: %+v", result)
	}
	const asc = `SELECT DISTINCT ON (1) g, id FROM t ORDER BY g, id`
	const desc = `SELECT DISTINCT ON (k) g AS k, id FROM t ORDER BY k, id DESC`
	if result := runVerify(t, dialect.Postgres, ddl, asc, desc, 2); result.Status != smt.StatusSat {
		t.Fatalf("expected different representatives: %+v", result)
	}
}
