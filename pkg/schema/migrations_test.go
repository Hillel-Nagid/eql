package schema

import (
	"slices"
	"strings"
	"testing"

	"eql/pkg/dialect"
)

func mustParse(t *testing.T, d dialect.Dialect, ddl string) (*Schema, []string) {
	t.Helper()
	s, warnings, err := ParseDDL(d, ddl)
	if err != nil {
		t.Fatalf("ParseDDL: %v (%v)", err, warnings)
	}
	if s.Dialect != d {
		t.Fatalf("lost dialect %q", d)
	}
	return s, warnings
}

func TestMySQLIgnoresIncompleteKeysAndUnenforcedChecks(t *testing.T) {
	s, w := mustParse(t, dialect.MySQL, `
		USE app;
		CREATE TABLE parent(id int PRIMARY KEY);
		CREATE TABLE child (
		  a int REFERENCES parent(id), b int CONSTRAINT b_ck CHECK (b>0) NOT ENFORCED,
		  c varchar(12), d int, CHECK (d>0) /*!80016 NOT ENFORCED */,
		  UNIQUE KEY mixed(a,(abs(b))), UNIQUE KEY pref(c(3)), UNIQUE KEY good(c,d),
		  CONSTRAINT enable_me CHECK(a>0) NOT ENFORCED, CONSTRAINT disable_me CHECK (b>0),
		  CONSTRAINT fk FOREIGN KEY(d) REFERENCES app.parent(id)
		);
		ALTER TABLE child ALTER CHECK disable_me NOT ENFORCED, ALTER CONSTRAINT enable_me ENFORCED;
		CREATE UNIQUE INDEX expr ON child (a,(abs(d)));
		ALTER TABLE child ADD UNIQUE INDEX short_key(c(1),a);
	`)
	if s.Namespace != "app" || countConstraints(s, "child", ConstraintUnique) != 1 ||
		countConstraints(s, "child", ConstraintCheck) != 1 || countConstraints(s, "child", ConstraintForeignKey) != 1 || len(w) < 8 {
		t.Fatalf("invalid constraints %+v, warnings: %v", s, w)
	}
	for _, c := range s.Constraints {
		if c.Kind == ConstraintUnique && c.Name != "good" || c.Kind == ConstraintCheck && c.Name != "enable_me" ||
			c.Kind == ConstraintForeignKey && c.Name != "fk" {
			t.Errorf("unexpected constraint: %+v", c)
		}
	}
}

func TestPostgresConstraintState(t *testing.T) {
	s, w := mustParse(t, dialect.Postgres, `
		CREATE TABLE app.parent (id int PRIMARY KEY);
		CREATE TABLE app.child (
			a int REFERENCES app.parent,
			b int REFERENCES app.parent(id) DEFERRABLE INITIALLY DEFERRED NOT ENFORCED,
			c int CONSTRAINT c_ck CHECK (c>0) NOT ENFORCED, d int, e int, f int,
			CONSTRAINT off_ck CHECK (d>0), CONSTRAINT old_nn NOT NULL e,
			CONSTRAINT off_fk FOREIGN KEY (f) REFERENCES app.parent NOT ENFORCED
		);
		ALTER TABLE app.child ALTER CONSTRAINT off_ck NOT ENFORCED;
		ALTER TABLE app.child ALTER CONSTRAINT c_ck ENFORCED;
		ALTER TABLE app.child ADD CONSTRAINT nn NOT NULL d NOT VALID;
		ALTER TABLE app.child DROP CONSTRAINT old_nn;
		ALTER TABLE app.child ADD CONSTRAINT nn2 NOT NULL f NOT VALID;
		ALTER TABLE app.child VALIDATE CONSTRAINT nn2;
		ALTER TABLE app.child ADD CONSTRAINT later CHECK (a>0) NOT VALID;
		ALTER TABLE app.child VALIDATE CONSTRAINT later;
	`)
	if s.Namespace != "app" || countConstraints(s, "child", ConstraintForeignKey) != 1 ||
		countConstraints(s, "child", ConstraintCheck) != 2 || s.IsNotNull("child", "d") ||
		s.IsNotNull("child", "e") || !s.IsNotNull("child", "f") || len(w) != 4 {
		t.Fatalf("invalid constraints %+v, warnings: %v", s, w)
	}
	for _, c := range s.Constraints {
		if c.Kind == ConstraintForeignKey && (!slices.Equal(c.RefColumns, []string{"id"}) || c.Columns[0] != "a") {
			t.Fatalf("incorrect FK %+v", c)
		}
	}
}

func TestDDLRemovesObsoleteConstraints(t *testing.T) {
	for _, tc := range []struct {
		d   dialect.Dialect
		ddl string
	}{
		{dialect.Postgres, `
			CREATE TABLE p (id serial PRIMARY KEY, age int NOT NULL, CONSTRAINT age_ck CHECK(age>0));
			CREATE TABLE c (a int REFERENCES p(id), b int, CONSTRAINT ck CHECK (b>0 AND a<b), UNIQUE (a,b));
			CREATE UNIQUE INDEX i ON c(a);
			DROP INDEX public.i;
			ALTER TABLE c DROP COLUMN b, ADD COLUMN b int;
			ALTER TABLE p DROP CONSTRAINT age_ck, ALTER COLUMN age DROP NOT NULL;
			DROP TABLE p CASCADE;
			CREATE TABLE p (id int);
		`},
		{dialect.MySQL, `
			CREATE TABLE p (id int PRIMARY KEY, age int, CONSTRAINT age_ck CHECK(age>0));
			CREATE TABLE c (a int, b int, CONSTRAINT ck CHECK (b>0), UNIQUE KEY ab(a,b), CONSTRAINT fk FOREIGN KEY (a) REFERENCES p(id));
			CREATE UNIQUE INDEX i ON c(a);
			DROP INDEX i ON c;
			ALTER TABLE c DROP FOREIGN KEY fk, DROP COLUMN b, ADD COLUMN b int;
			ALTER TABLE c DROP INDEX ab;
			ALTER TABLE p DROP CHECK age_ck, DROP PRIMARY KEY;
			DROP TABLE p;
			CREATE TABLE p (id int);
		`},
	} {
		s, w := mustParse(t, tc.d, tc.ddl)
		if len(s.Tables) != 2 || len(s.Constraints) != 0 || len(w) != 0 {
			t.Fatalf("%s: stale constraints %+v, warnings: %v", tc.d, s, w)
		}
	}
}

func TestDDLColumnChanges(t *testing.T) {
	s, _ := mustParse(t, dialect.MySQL, `
		CREATE TABLE c (id int PRIMARY KEY, a int, b int, UNIQUE KEY ab (a,b)) COLLATE=utf8mb4_bin;
		ALTER TABLE c DROP PRIMARY KEY, DROP COLUMN b, CHANGE COLUMN a renamed int unsigned FIRST;
		ALTER TABLE c ADD COLUMN label varchar(20) AFTER renamed;
	`)
	cols := s.Tables[0].Columns
	if len(cols) != 3 || cols[0].Name != "renamed" || !cols[0].Unsigned || cols[1].Collation != "utf8mb4_bin" ||
		cols[2].Name != "id" || countConstraints(s, "c", ConstraintPrimaryKey) != 0 ||
		countConstraints(s, "c", ConstraintUnique) != 1 || !slices.Equal(s.Constraints[0].Columns, []string{"renamed"}) {
		t.Fatalf("altered schema %+v", s)
	}
	s, _ = mustParse(t, dialect.Postgres, `
		CREATE TABLE parent (a int PRIMARY KEY);
		CREATE TABLE child (x int REFERENCES parent(a), y int NOT NULL, CHECK(y>x));
		ALTER TABLE parent RENAME COLUMN a TO id;
		ALTER TABLE parent RENAME TO p;
		ALTER TABLE child RENAME COLUMN x TO ref;
		ALTER TABLE child ALTER COLUMN y DROP NOT NULL;
		ALTER TABLE child ADD COLUMN IF NOT EXISTS y text NOT NULL;
	`)
	if s.IsNotNull("child", "y") || countConstraints(s, "child", ConstraintForeignKey) != 1 ||
		countConstraints(s, "child", ConstraintCheck) != 1 {
		t.Fatalf("altered schema %+v", s)
	}
	for _, k := range s.Constraints {
		if k.Kind == ConstraintForeignKey && (k.RefTable != "p" || k.RefColumns[0] != "id" || k.Columns[0] != "ref") ||
			k.Kind == ConstraintCheck && k.Check.OtherCol != "ref" {
			t.Fatalf("stale reference %+v", k)
		}
	}
}

func TestDDLNamespaceIsolation(t *testing.T) {
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		s, w := mustParse(t, d, `CREATE TABLE app.p (id int PRIMARY KEY); CREATE TABLE app.c(id int, FOREIGN KEY (id) REFERENCES other.p(id));`)
		if countConstraints(s, "c", ConstraintForeignKey) != 0 || len(w) == 0 {
			t.Fatalf("wrong local binding for %s: %+v %v", d, s, w)
		}
		_, _, err := ParseDDL(d, `CREATE TABLE app.p (id int); ALTER TABLE other.p ADD COLUMN c int;`)
		if err == nil || !strings.Contains(err.Error(), "multiple schemas") {
			t.Fatalf("expected namespace error, got %v", err)
		}
	}
}
