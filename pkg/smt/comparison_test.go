package smt_test

import (
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/smt"
)

func TestRowAndQuantifiedComparisons(t *testing.T) {
	const ddl = "CREATE TABLE t (a INT, b INT);"
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		for _, pair := range [][2]string{
			{"SELECT (a,b) >= (1,2) FROM t", "SELECT a > 1 OR (a = 1 AND b >= 2) FROM t"},
			{"SELECT ROW(a,b) <> ROW(2,NULL) FROM t", "SELECT NOT (a = 2 AND b = NULL) FROM t"},
			{"SELECT (a,b) NOT IN ((1,NULL),(2,3)) FROM t", "SELECT NOT ((a=1 AND b=NULL) OR (a=2 AND b=3)) FROM t"},
			{"SELECT (a,b) < (SELECT 1,2) FROM t", "SELECT a<1 OR (a=1 AND b<2) FROM t"},
			{"SELECT ((1,2) = (SELECT 1,2 WHERE 1=0)) IS NULL", "SELECT 1=1"},
			{"SELECT a > SOME (SELECT b FROM t) FROM t", "SELECT NOT (a <= ALL (SELECT b FROM t)) FROM t"},
			{"SELECT MAX(a) <> ALL (SELECT b FROM t) FROM t", "SELECT MAX(a) NOT IN (SELECT b FROM t) FROM t"},
			{"SELECT a = ANY (SELECT b FROM t WHERE b=x.a) FROM t x", "SELECT a IN (SELECT b FROM t WHERE b=x.a) FROM t x"},
			{"SELECT NULL < ALL (SELECT a FROM t WHERE 1=0)", "SELECT 1=1"},
			{"SELECT NULL < ANY (SELECT a FROM t WHERE 1=0)", "SELECT 1=0"},
			{"SELECT (2 > ALL (SELECT 1 UNION ALL SELECT NULL)) IS NULL", "SELECT 1=1"},
			{"SELECT 2 > ALL (SELECT 3 UNION ALL SELECT NULL)", "SELECT 1=0"},
			{"SELECT 2 > ANY (SELECT 1 UNION ALL SELECT NULL)", "SELECT 1=1"},
		} {
			t.Run(string(d)+"/"+pair[0], func(t *testing.T) {
				res := runVerify(t, d, ddl, pair[0], pair[1], 2)
				if res.Status != smt.StatusUnsat {
					t.Fatalf("expected UNSAT, got %+v", res)
				}
			})
		}
	}
	for _, pair := range [][2]string{
		{"SELECT (a,b) IS NULL,(a,b) IS NOT NULL FROM t", "SELECT a IS NULL AND b IS NULL,a IS NOT NULL AND b IS NOT NULL FROM t"},
		{"SELECT (a,b) BETWEEN (1,2) AND (3,4) FROM t", "SELECT (a,b) >= (1,2) AND (a,b) <= (3,4) FROM t"},
		{"SELECT (a,b) IS DISTINCT FROM (NULL,2) FROM t", "SELECT a IS NOT NULL OR b IS DISTINCT FROM 2 FROM t"},
		{"SELECT (a,b) < ANY (SELECT 1,NULL UNION ALL SELECT 2,3) FROM t", "SELECT (a,b)<(1,NULL) OR (a,b)<(2,3) FROM t"},
		{"SELECT a >= ALL (ARRAY[1,2,NULL]) FROM t", "SELECT a>=1 AND a>=2 AND a>=NULL FROM t"},
		{"SELECT a >= ALL (ARRAY[]::int[]) FROM t", "SELECT TRUE FROM t"},
		{"SELECT a = SOME (ARRAY[]::int[]) FROM t", "SELECT FALSE FROM t"},
		{"SELECT (a < ANY (NULL::int[])) IS NULL FROM t", "SELECT TRUE FROM t"},
		{"SELECT a = ANY (ARRAY[1,2]::int[]) FROM t", "SELECT a IN (1,2) FROM t"},
	} {
		res := runVerify(t, dialect.Postgres, ddl, pair[0], pair[1], 2)
		if res.Status != smt.StatusUnsat {
			t.Errorf("%s: expected UNSAT, got %+v", pair[0], res)
		}
	}
}
