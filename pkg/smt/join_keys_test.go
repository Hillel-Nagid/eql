package smt_test

import (
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/smt"
)

func TestJoinKeyProjection(t *testing.T) {
	const ddl = "CREATE TABLE t (x INT, k INT); CREATE TABLE u (k INT, y INT); CREATE TABLE v (k INT, z INT);"
	for _, d := range []dialect.Dialect{dialect.MySQL, dialect.Postgres} {
		pairs := [][2]string{
			{"SELECT * FROM t LEFT JOIN u USING(k)", "SELECT t.k,t.x,u.y FROM t LEFT JOIN u ON t.k=u.k"},
			{"SELECT k,t.*,u.* FROM t NATURAL RIGHT JOIN u", "SELECT u.k,t.x,t.k,u.k,u.y FROM t RIGHT JOIN u ON t.k=u.k"},
			{"SELECT * FROM t NATURAL JOIN u JOIN v USING(k)", "SELECT t.k,x,y,z FROM t JOIN u ON t.k=u.k JOIN v ON t.k=v.k"},
			{"SELECT k FROM t RIGHT JOIN u USING(k) WHERE t.k IS NULL", "SELECT u.k FROM t RIGHT JOIN u ON t.k=u.k WHERE t.k IS NULL"},
			{"SELECT a.* FROM (SELECT * FROM t NATURAL JOIN u) a", "SELECT t.k,x,y FROM t JOIN u ON t.k=u.k"},
		}
		if d == dialect.Postgres {
			pairs = append(pairs, [2]string{
				"SELECT *,t.k,u.k FROM t FULL JOIN u USING(k)",
				"SELECT COALESCE(t.k,u.k),x,y,t.k,u.k FROM t FULL JOIN u ON t.k=u.k",
			}, [2]string{
				"SELECT j.* FROM (t NATURAL FULL JOIN u) j",
				"SELECT COALESCE(t.k,u.k),x,y FROM t FULL JOIN u ON t.k=u.k",
			}, [2]string{
				"SELECT j.*,t.k,u.k FROM t FULL JOIN u USING(k) AS j",
				"SELECT COALESCE(t.k,u.k),t.k,u.k FROM t FULL JOIN u ON t.k=u.k",
			})
		}
		for _, pair := range pairs {
			t.Run(string(d)+"/"+pair[0], func(t *testing.T) {
				res := runVerify(t, d, ddl, pair[0], pair[1], 2)
				if res.Status != smt.StatusUnsat {
					t.Fatalf("expected UNSAT, got %+v", res)
				}
			})
		}
	}
}
