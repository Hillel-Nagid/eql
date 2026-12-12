package frontend

import (
	"testing"

	"eql/pkg/dialect"
)

func TestGroupingSetsValidation(t *testing.T) {
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		s := testSchema(t, d)
		g := "ROLLUP(dept_id, salary)"
		if d == dialect.MySQL {
			g = "dept_id, salary WITH ROLLUP"
		}
		for _, query := range []string{
			`SELECT dept_id, salary, GROUPING(dept_id, salary), SUM(id) FROM users GROUP BY ` + g,
			`SELECT dept_id, COUNT(*), LAG(COUNT(*)) OVER (ORDER BY dept_id) FROM users GROUP BY dept_id`,
			`SELECT dept_id FROM users ORDER BY FIRST_VALUE(id) OVER (PARTITION BY dept_id ORDER BY id)`,
		} {
			if a := AnalyzeSingle(d, "q", query, s); a.HasBlocking() || a.IR == nil {
				t.Errorf("%s: expected successful lowering for %s, got %+v", d, query, a.Issues)
			}
		}
		for _, query := range []string{
			`SELECT GROUPING(id) FROM users GROUP BY ` + g,
			`SELECT LAG(id) OVER () FROM users GROUP BY 1`,
			`SELECT COUNT(*) FROM users HAVING LAG(1) OVER () = 1`,
		} {
			if a := AnalyzeSingle(d, "q", query, s); !a.HasBlocking() {
				t.Errorf("%s: expected rejection of %s", d, query)
			}
		}
	}
	s := testSchema(t, dialect.Postgres)
	for _, q := range []string{
		`SELECT name FROM users GROUP BY GROUPING SETS (id, ())`,
		`SELECT COUNT(*) FROM users GROUP BY CUBE(id, name, dept_id, salary, id, name, dept_id)`,
	} {
		if a := AnalyzeSingle(dialect.Postgres, "q", q, s); !a.HasBlocking() {
			t.Errorf("expected rejection of %s", q)
		}
	}
}

func TestSubtotalNullability(t *testing.T) {
	for d, group := range map[dialect.Dialect]string{
		dialect.Postgres: `ROLLUP(salary)`,
		dialect.MySQL:    `salary WITH ROLLUP`,
	} {
		a := AnalyzeSingle(d, "q", `SELECT salary, COUNT(*), COALESCE(salary, 0) FROM users GROUP BY `+group, testSchema(t, d))
		if a.HasBlocking() || a.IR == nil {
			t.Fatalf("%s: %+v", d, a.Issues)
		}
		attrs := a.IR.OutputAttrs()
		if !attrs[0].Nullable || attrs[1].Nullable || attrs[2].Nullable {
			t.Errorf("%s: expected only the subtotal key to allow NULL: %+v", d, attrs)
		}
	}
}
