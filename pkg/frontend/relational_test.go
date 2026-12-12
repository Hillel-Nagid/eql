package frontend

import (
	"testing"

	"eql/pkg/dialect"
)

func TestRelationalResolutionFailsClosed(t *testing.T) {
	for _, d := range []dialect.Dialect{dialect.MySQL, dialect.Postgres} {
		s := testSchema(t, d)
		for _, q := range []string{
			"SELECT * FROM other.users",
			"SELECT other.users.id FROM users",
			"SELECT other.users.* FROM users",
			"SELECT other.abs(id) FROM users",
			"SELECT u.* FROM users u JOIN depts u USING(id)",
			"SELECT * FROM users JOIN depts USING(id,id)",
			"SELECT * FROM users JOIN depts USING(salary)",
			"SELECT * FROM users u CROSS JOIN depts d JOIN users x USING(id)",
			"SELECT (id,salary) = (1,2,3) FROM users",
			"SELECT (id,salary) IN ((1,2),(3,4,5)) FROM users",
			"SELECT id = ANY (SELECT id,title FROM depts) FROM users",
			"SELECT (id,salary) = (SELECT id,dept_id FROM users) FROM users",
			"SELECT id IN (SELECT id FROM depts) FROM users GROUP BY salary IN (SELECT id FROM depts)",
			"SELECT (SELECT u.salary FROM depts u) FROM users u",
		} {
			if a := AnalyzeSingle(d, "q", q, s); !a.HasBlocking() {
				t.Errorf("%s accepted %s", d, q)
			}
		}
		for _, pair := range [][2]string{
			{"SELECT id > ALL (SELECT id FROM depts) FROM users", "SELECT id > ANY (SELECT id FROM depts) FROM users"},
			{"SELECT id = SOME (SELECT id FROM depts) FROM users", "SELECT id < SOME (SELECT id FROM depts) FROM users"},
			{"SELECT id FROM users u RIGHT JOIN depts d USING(id)", "SELECT u.id FROM users u RIGHT JOIN depts d USING(id)"},
		} {
			a := AnalyzePair(d, pair[0], pair[1], s, AnalyzeOptions{})
			if !a.CanVerify() || a.StructurallyIdentical {
				t.Errorf("%s: expected different IRs for %q: %+v", d, pair, a.Issues)
			}
		}
	}
}

func TestPostgresQualifiedNames(t *testing.T) {
	s := testSchema(t, dialect.Postgres)
	for _, q := range []string{
		"SELECT users.id FROM (users JOIN depts USING(id)) AS j",
		"SELECT users.id FROM (SELECT id FROM users)",
		"SELECT id::other.int4 FROM users",
		"SELECT id = ANY ($1::other.int4[]) FROM users",
		"SELECT COUNT(u.*) FROM users u",
	} {
		if a := AnalyzeSingle(dialect.Postgres, "q", q, s); !a.HasBlocking() {
			t.Errorf("accepted %s", q)
		}
	}
}

func TestProjectedUsingKeysAndColumnLabels(t *testing.T) {
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		s := testSchema(t, d)
		for _, q := range []string{
			`SELECT id FROM (SELECT u.id FROM users u JOIN depts d USING(id)) AS j`,
			`WITH j AS (SELECT u.* FROM users u JOIN depts d USING(id)) SELECT id FROM j`,
		} {
			a := AnalyzeSingle(d, "q", q, s)
			if a.HasBlocking() || a.IR == nil || len(a.IR.OutputAttrs()) != 1 || a.IR.OutputAttrs()[0].QualifiedOnly {
				t.Errorf("%s lost projected key in %s: %+v", d, q, a.Issues)
			}
		}
		alias := `"UserKey"`
		if d == dialect.MySQL {
			alias = "`UserKey`"
		}
		queries := []string{
			`SELECT * FROM (SELECT id AS ` + alias + ` FROM users) AS j`,
			`WITH j(` + alias + `) AS (SELECT id FROM users) SELECT * FROM j`,
		}
		if d == dialect.Postgres {
			queries = append(queries, `SELECT * FROM users AS j("UserKey")`,
				`SELECT * FROM (SELECT id FROM users) AS j("UserKey")`)
		}
		for _, q := range queries {
			a := AnalyzeSingle(d, "q", q, s)
			if a.HasBlocking() || a.IR == nil || len(a.IR.OutputAttrs()) == 0 || a.IR.OutputAttrs()[0].Label != "UserKey" {
				t.Errorf("%s lost output label in %s: %+v", d, q, a.Issues)
			}
		}
	}
}
