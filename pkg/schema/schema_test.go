package schema

import (
	"testing"

	"eql/pkg/dialect"
)

func TestParseMySQLDDL(t *testing.T) {
	ddl := `
CREATE TABLE departments (
    id INT PRIMARY KEY AUTO_INCREMENT,
    name VARCHAR(64) NOT NULL UNIQUE
);
CREATE TABLE employees (
    id INT PRIMARY KEY,
    dept_id INT,
    salary INT NOT NULL CHECK (salary > 0),
    status VARCHAR(20) CHECK (status IN ('active', 'inactive')),
    FOREIGN KEY (dept_id) REFERENCES departments(id)
);`

	s, warns, err := ParseDDL(dialect.MySQL, ddl)
	if err != nil {
		t.Fatalf("ParseDDL(MySQL) failed: %v", err)
	}
	if len(warns) != 0 {
		t.Fatalf("unexpected warnings: %v", warns)
	}
	if len(s.Tables) != 2 {
		t.Fatalf("expected 2 tables, got %d", len(s.Tables))
	}
	if !s.IsNotNull("departments", "id") || !s.IsNotNull("departments", "name") {
		t.Fatalf("expected departments.id and departments.name to be NOT NULL")
	}
	if s.IsNotNull("employees", "dept_id") {
		t.Fatalf("expected employees.dept_id to be nullable")
	}
	if !s.IsNotNull("employees", "salary") {
		t.Fatalf("expected employees.salary to be NOT NULL")
	}

	var hasPK, hasFK, hasCheck, hasAutoInc, hasUnique bool
	for _, c := range s.Constraints {
		switch c.Kind {
		case ConstraintPrimaryKey:
			hasPK = true
		case ConstraintForeignKey:
			hasFK = true
		case ConstraintCheck:
			hasCheck = true
		case ConstraintAutoInc:
			hasAutoInc = true
		case ConstraintUnique:
			hasUnique = true
		}
	}
	if !hasPK || !hasFK || !hasCheck || !hasAutoInc || !hasUnique {
		t.Fatalf("missing expected constraints: pk=%v fk=%v check=%v autoinc=%v uniq=%v",
			hasPK, hasFK, hasCheck, hasAutoInc, hasUnique)
	}
}

func TestParsePostgresDDL(t *testing.T) {
	ddl := `
CREATE TABLE users (
    id SERIAL PRIMARY KEY,
    email TEXT NOT NULL UNIQUE,
    age INT CHECK (age BETWEEN 0 AND 150)
);
CREATE TABLE orders (
    id BIGINT PRIMARY KEY,
    user_id INT NOT NULL REFERENCES users(id),
    amount NUMERIC(10, 2) NOT NULL CHECK (amount >= 0),
    created_at DATE
);`

	s, warns, err := ParseDDL(dialect.Postgres, ddl)
	if err != nil {
		t.Fatalf("ParseDDL(Postgres) failed: %v", err)
	}
	if len(warns) != 0 {
		t.Fatalf("unexpected warnings: %v", warns)
	}
	if len(s.Tables) != 2 {
		t.Fatalf("expected 2 tables, got %d", len(s.Tables))
	}
	orders, ok := s.TableByName("orders")
	if !ok {
		t.Fatalf("missing orders table")
	}
	amt, _, ok := orders.ColumnByName("amount")
	if !ok || amt.Type != TypeFloat {
		t.Fatalf("expected orders.amount to be TypeFloat, got %+v", amt)
	}
	if !s.IsNotNull("orders", "user_id") {
		t.Fatalf("expected orders.user_id to be NOT NULL")
	}
	if s.IsNotNull("orders", "created_at") {
		t.Fatalf("expected orders.created_at to be nullable")
	}
}

func TestParsePostgres18DDLFeatures(t *testing.T) {
	ddl := `
CREATE TABLE events (
    id INT PRIMARY KEY,
    score INT CHECK (score >= 0),
    unenforced_score INT CHECK (unenforced_score > 100) NOT ENFORCED,
    doubled INT GENERATED ALWAYS AS (score * 2) VIRTUAL
);`

	s, warns, err := ParseDDL(dialect.Postgres, ddl)
	if err != nil {
		t.Fatalf("ParseDDL(Postgres 18) failed: %v", err)
	}
	if len(warns) == 0 {
		t.Fatalf("expected warning for NOT ENFORCED constraint")
	}
	checkCount := 0
	for _, c := range s.Constraints {
		if c.Kind == ConstraintCheck {
			checkCount++
			if c.Check.Column != "score" {
				t.Fatalf("expected only enforced score CHECK, got column %q", c.Check.Column)
			}
		}
	}
	if checkCount != 1 {
		t.Fatalf("expected exactly 1 enforced CHECK constraint, got %d", checkCount)
	}
}

func TestGeneratorAndUnsignedMetadata(t *testing.T) {
	s, warnings, err := ParseDDL(dialect.MySQL, `CREATE TABLE ids (
		id bigint unsigned auto_increment, key(id),
		amount decimal(12,2) unsigned, code tinyint zerofill, delta int);`)
	if err != nil || len(warnings) > 0 {
		t.Fatalf("parse: %v %v", err, warnings)
	}
	cols := s.Tables[0].Columns
	if cols[0].Nullable || !cols[0].Unsigned || cols[0].BitWidth != 64 ||
		!cols[1].Unsigned || cols[1].Precision != 12 || cols[1].Scale != 2 ||
		!cols[2].Unsigned || cols[2].BitWidth != 8 || cols[3].Unsigned {
		t.Fatalf("bad MySQL columns: %+v", cols)
	}
	if countConstraints(s, "ids", ConstraintUnique) != 0 {
		t.Fatal("a nonunique auto_increment index is not a unique key")
	}
	s, _, err = ParseDDL(dialect.Postgres, `CREATE TABLE ids (id serial8, code smallserial);`)
	if err != nil || countConstraints(s, "ids", ConstraintAutoInc) != 2 ||
		s.Tables[0].Columns[0].BitWidth != 64 || !s.IsNotNull("ids", "id") {
		t.Fatalf("serial metadata: %+v, %v", s, err)
	}
	meta := &Schema{Constraints: []Constraint{{Kind: ConstraintAutoInc}}}
	if meta.HasIntegrityConstraints() {
		t.Fatal("a generator alone is not an integrity constraint")
	}
}
