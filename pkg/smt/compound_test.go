package smt_test

import (
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/smt"
)

func TestCompoundQueries(t *testing.T) {
	const ddl = "CREATE TABLE t (id INT)"
	for _, tc := range []struct {
		dialect dialect.Dialect
		q1, q2  string
	}{
		{dialect.Postgres, "VALUES (3),(1),(2) ORDER BY 1 OFFSET 1 FETCH FIRST 1 ROW ONLY", "SELECT 2 ORDER BY 1"},
		{dialect.Postgres, "SELECT * FROM (VALUES (1),(2) ORDER BY column1 DESC LIMIT 1) AS v(n)", "SELECT 2"},
		{dialect.Postgres, "VALUES (1),(2.5) ORDER BY 1 DESC LIMIT 1", "SELECT 2.5 ORDER BY 1"},
		{dialect.Postgres, "WITH x AS (SELECT 2 n) VALUES ((SELECT n FROM x)) LIMIT ALL", "SELECT 2"},
		{dialect.Postgres, "SELECT k FROM t CROSS JOIN LATERAL (VALUES (t.id),(0) LIMIT 1) v(k)", "SELECT id FROM t"},
		{dialect.Postgres, "SELECT 1 UNION ALL SELECT 2 ORDER BY 1 DESC LIMIT 1", "SELECT 2 ORDER BY 1"},
		{dialect.MySQL, "SELECT 1 UNION ALL SELECT 2 INTERSECT SELECT 3", "SELECT 1"},
		{dialect.MySQL, "SELECT 1 EXCEPT SELECT 1 INTERSECT ALL SELECT 2", "SELECT 1"},
		{dialect.MySQL, "(SELECT 1 UNION ALL SELECT 2) INTERSECT SELECT 3", "SELECT 1 WHERE 1=0"},
		{dialect.MySQL, "SELECT 1 UNION ALL (SELECT 2 UNION ALL SELECT 3 ORDER BY 1 DESC LIMIT 1)", "SELECT 1 UNION ALL SELECT 3"},
		{dialect.MySQL, "SELECT 1 UNION ALL SELECT 2 ORDER BY 1 DESC LIMIT 1", "SELECT 2 ORDER BY 1"},
		{dialect.MySQL, "SELECT 1 UNION ALL SELECT 1 EXCEPT ALL SELECT 1 UNION ALL SELECT 3", "SELECT 1 UNION ALL SELECT 3"},
	} {
		t.Run(string(tc.dialect)+"/"+tc.q1, func(t *testing.T) {
			res := runVerify(t, tc.dialect, ddl, tc.q1, tc.q2, 2)
			if res.Status != smt.StatusUnsat {
				t.Fatalf("expected UNSAT, got %+v", res)
			}
		})
	}
}
