package smt_test

import (
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/smt"
)

func TestGroupingSets(t *testing.T) {
	const ddl = `CREATE TABLE t (id INT PRIMARY KEY, a INT, b INT)`
	const pg, my = dialect.Postgres, dialect.MySQL
	for _, tc := range []struct {
		d          dialect.Dialect
		q, rewrite string
	}{
		{pg, `SELECT a,b,GROUPING(a,b),COUNT(*) FROM t GROUP BY CUBE(a,b)`,
			`SELECT a,b,0,COUNT(*) FROM t GROUP BY a,b
			 UNION ALL SELECT a,NULL,1,COUNT(*) FROM t GROUP BY a
			 UNION ALL SELECT NULL,b,2,COUNT(*) FROM t GROUP BY b
			 UNION ALL SELECT NULL,NULL,3,COUNT(*) FROM t`},
		{pg, `SELECT COALESCE(a,5),SUM(a) FROM t GROUP BY ROLLUP(a,b) HAVING GROUPING(b) = 1`,
			`SELECT COALESCE(a,5),SUM(a) FROM t GROUP BY a UNION ALL SELECT 5,SUM(a) FROM t`},
		{pg, `SELECT a,b,COUNT(*) FROM t GROUP BY GROUPING SETS ((a,b), (), (a,b))`,
			`SELECT a,b,COUNT(*) FROM t GROUP BY a,b UNION ALL SELECT NULL,NULL,COUNT(*) FROM t UNION ALL SELECT a,b,COUNT(*) FROM t GROUP BY a,b`},
		{pg, `SELECT a,b,COUNT(*) FROM t GROUP BY DISTINCT a, ROLLUP((a,b)), GROUPING SETS (a, ())`,
			`SELECT a,b,COUNT(*) FROM t GROUP BY a,b UNION ALL SELECT a,NULL,COUNT(*) FROM t GROUP BY a`},
		{pg, `SELECT DISTINCT GROUPING(a) FROM t GROUP BY GROUPING SETS (a, (), ())`,
			`SELECT 0 FROM t UNION SELECT 1`},
		{my, `SELECT a,b,GROUPING(a,b),COUNT(*) FROM t GROUP BY a,b WITH ROLLUP`,
			`SELECT a,b,0,COUNT(*) FROM t GROUP BY a,b
			 UNION ALL SELECT a,NULL,1,COUNT(*) FROM t GROUP BY a
			 UNION ALL SELECT NULL,NULL,3,COUNT(*) FROM t HAVING COUNT(*)>0`},
		{my, `SELECT a,COUNT(*) FROM t GROUP BY a WITH ROLLUP HAVING GROUPING(a) = 1`,
			`SELECT NULL,COUNT(*) FROM t HAVING COUNT(*)>0`},
	} {
		if res := runVerify(t, tc.d, ddl, tc.q, tc.rewrite, 2); res.Status != smt.StatusUnsat {
			t.Errorf("%s: %s: expected equivalent, got %+v", tc.d, tc.q, res)
		}
	}
	for _, d := range []dialect.Dialect{pg, my} {
		const grouped = `SELECT a, LAG(COUNT(*)) OVER (ORDER BY a) FROM t GROUP BY a HAVING COUNT(*) > 0`
		const derived = `SELECT a, LAG(c) OVER (ORDER BY a) FROM (SELECT a, COUNT(*) AS c FROM t GROUP BY a HAVING COUNT(*) > 0) g`
		if res := runVerify(t, d, ddl, grouped, derived, 2); res.Status != smt.StatusUnsat {
			t.Errorf("%s: expected equivalent grouped LAG, got %+v", d, res)
		}
	}
}
