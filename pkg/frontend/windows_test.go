package frontend

import (
	"testing"

	"eql/pkg/dialect"
)

func TestNamedAndNavigationWindows(t *testing.T) {
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		s := testSchema(t, d)
		alias := `SELECT FIRST_VALUE(salary) OVER f, LEAD(name, 2, 'none') OVER w FROM users
			WINDOW p AS (PARTITION BY dept_id), w AS (p ORDER BY id DESC), f AS (w ROWS 1 PRECEDING)`
		inline := `SELECT FIRST_VALUE(salary) OVER (PARTITION BY dept_id ORDER BY id DESC ROWS 1 PRECEDING),
			LEAD(name, 2, 'none') OVER (PARTITION BY dept_id ORDER BY id DESC) FROM users`
		pa := AnalyzePair(d, alias, inline, s, AnalyzeOptions{MaxBound: 1})
		if !pa.CanVerify() || !pa.StructurallyIdentical || pa.RecommendedMinBound < 3 {
			t.Fatalf("%s: expected resolved windows and raised threshold, got %+v", d, pa)
		}
		for _, q := range []string{
			`SELECT SUM(id) OVER missing FROM users`,
			`SELECT LAG(id) OVER w FROM users WINDOW w AS (w)`,
			`SELECT RANK() OVER w FROM users WINDOW w AS (), w AS ()`,
			`SELECT LEAD(id) OVER (w ORDER BY name) FROM users WINDOW w AS (ORDER BY id)`,
			`SELECT LAG(LEAD(id) OVER ()) OVER () FROM users`,
			`SELECT NTH_VALUE(id, 2) OVER () FROM users`,
		} {
			a := AnalyzeSingle(d, "q", q, s)
			if !a.HasBlocking() {
				t.Errorf("%s: expected rejection of %s", d, q)
			}
		}
		for _, alt := range []string{`LAG(id, 2, 0)`, `LAG(id, 1, 1)`} {
			pa := AnalyzePair(d, `SELECT LAG(id, 1, 0) OVER () FROM users`, `SELECT `+alt+` OVER () FROM users`, s, AnalyzeOptions{})
			if !pa.CanVerify() || pa.StructurallyIdentical {
				t.Errorf("%s: expected distinct window arguments, got %+v", d, pa)
			}
		}
	}
}
