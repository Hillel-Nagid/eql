package frontend

import (
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/schema"
)

func TestGroupDependencies(t *testing.T) {
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		s, _, err := schema.ParseDDL(d, `CREATE TABLE t (
			a INT, b INT, v INT, u INT NOT NULL UNIQUE, n INT UNIQUE, PRIMARY KEY (a,b)
		)`)
		if err != nil {
			t.Fatal(err)
		}
		for _, tc := range []struct {
			q  string
			ok bool
		}{
			{`SELECT x.v FROM t x GROUP BY x.b, x.a HAVING x.u > 0 ORDER BY x.n`, true},
			{`SELECT y.v FROM t x JOIN t y ON x.a=y.a GROUP BY y.a, y.b`, true},
			{`SELECT y.v FROM t x JOIN t y ON x.a=y.a GROUP BY x.a, x.b`, false},
			{`SELECT v FROM t GROUP BY u`, d == dialect.MySQL},
			{`SELECT v FROM t GROUP BY n`, false},
			{`SELECT v FROM t GROUP BY a`, false},
			{`SELECT v FROM t GROUP BY a + 1, b`, false},
			{`SELECT t.v FROM (SELECT 1 AS a, 1 AS b, v FROM t) t GROUP BY t.a, t.b`, false},
			{`SELECT COALESCE(v,1) FROM t GROUP BY COALESCE(a,1)`, false},
		} {
			a := AnalyzeSingle(d, "q", tc.q, s)
			if a.HasBlocking() == tc.ok || !tc.ok && !hasCode(a.Issues, CodeInvalidGroupBy) {
				t.Errorf("%s: %s: expected valid=%t, got %+v", d, tc.q, tc.ok, a.Issues)
			}
		}
	}
}
