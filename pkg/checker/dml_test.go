package checker

import (
	"context"
	"strings"
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/schema"
)

const dmlDDL = `CREATE TABLE t (id int PRIMARY KEY, x int, y int);
CREATE TABLE sink (a int, b int);`

func TestDMLEquivalentPostStates(t *testing.T) {
	skipIfNoZ3(t)
	for _, tc := range []struct{ name, q1, q2 string }{
		{"update", `UPDATE t AS a SET x = a.x + 1 WHERE a.id > 0`, `UPDATE t SET x = 1 + x WHERE id >= 1`},
		{"unknown predicate", `UPDATE t SET y = 0 WHERE x > 1`, `UPDATE t SET y = CASE WHEN x > 1 THEN 0 ELSE y END`},
		{"simultaneous assignments", `UPDATE t SET x=y,y=x`, `UPDATE t SET y=x,x=y`},
		{"delete all", `DELETE FROM t`, `DELETE FROM t WHERE true`},
		{"same state not same affected count", `UPDATE t SET x=x`, `DELETE FROM t WHERE false`},
		{"insert order", `INSERT INTO sink (b,a) VALUES (2,1),(3,NULL)`, `INSERT INTO sink VALUES (NULL,3),(1,2)`},
		{"insert select", `INSERT INTO sink (b,a) SELECT y,x FROM t WHERE id > 1`, `INSERT INTO sink SELECT x,y FROM t WHERE id >= 2`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := CheckDML(context.Background(), DMLRequest{DDL: dmlDDL, Q1: tc.q1, Q2: tc.q2, MaxBound: 2})
			if r.Verdict != VerdictEquivalent && r.Verdict != VerdictEquivalentBounded {
				t.Fatalf("expected same post-state: %+v", r)
			}
			if r.Method != "dml_state" || !strings.Contains(r.Summary, "Post-state") || r.Semantics != "bag" {
				t.Fatalf("missing state scope: %+v", r)
			}
		})
	}
}

func TestDMLCounterexample(t *testing.T) {
	skipIfNoZ3(t)
	req := DMLRequest{DDL: dmlDDL, MaxBound: 1,
		Q1: `DELETE FROM t WHERE x = 1`, Q2: `DELETE FROM t WHERE x = 1 OR x IS NULL`}
	r := CheckDML(context.Background(), req)
	ce := r.Counterexample
	if r.Verdict != VerdictNotEquivalent || ce == nil || ce.LiveVerified ||
		len(ce.Q1Result.Rows) != 1 || ce.Q1Result.Rows[0][1] != nil || len(ce.Q2Result.Rows) != 0 {
		t.Fatalf("DELETE should retain UNKNOWN rows: %+v (%+v)", r, ce)
	}
	req.Q1, req.Q2 = `UPDATE t SET x = y, y = x`, `UPDATE t SET x = y, y = y`
	if r = CheckDML(context.Background(), req); r.Verdict != VerdictNotEquivalent {
		t.Fatalf("SET must read old values: %+v", r)
	}
	req.Q1, req.Q2 = `INSERT INTO sink VALUES (1,2),(1,2)`, `INSERT INTO sink VALUES (1,2)`
	if r = CheckDML(context.Background(), req); r.Verdict != VerdictNotEquivalent {
		t.Fatalf("INSERT must preserve duplicate multiplicities: %+v", r)
	}
}

func TestDMLUnsupported(t *testing.T) {
	for _, q := range []string{
		"SELECT * FROM t", "TRUNCATE t", "UPDATE public.t SET x=1", "DELETE FROM ONLY t",
		"DELETE FROM t RETURNING id", "DELETE FROM t USING sink", "UPDATE t SET x = a FROM sink",
		"WITH s AS (SELECT 1) DELETE FROM t", "UPDATE t SET x = DEFAULT", "UPDATE t SET x=1, x=2",
		"UPDATE t SET x = random()", "UPDATE t SET x = (SELECT a FROM sink)", "UPDATE t SET id=0",
		"UPDATE t SET (x,y) = (1,2)", "DELETE FROM t WHERE EXISTS (SELECT 1 FROM sink)",
		"INSERT INTO t VALUES (1,2,3)", "INSERT INTO sink(a) VALUES (1)", "INSERT INTO sink DEFAULT VALUES",
		"INSERT INTO sink VALUES (1,2) ON CONFLICT DO NOTHING", "INSERT INTO sink VALUES (1,2) RETURNING a",
		"INSERT INTO sink SELECT x,y FROM t LIMIT 1", "INSERT INTO sink VALUES (1,DEFAULT)",
	} {
		r := CheckDML(context.Background(), DMLRequest{DDL: dmlDDL, Q1: q, Q2: q, StaticOnly: true})
		if r.Verdict != VerdictUnsupported || len(r.BlockingIssues) == 0 || r.BlockingIssues[0].Query != "q1" {
			t.Errorf("expected unsupported %q: %+v", q, r)
		}
	}
	for _, ddl := range []string{
		`CREATE TABLE t(x int, y int GENERATED ALWAYS AS (x + 1) STORED)`,
		`CREATE TABLE t(x int CHECK (x > 1))`,
		`CREATE TABLE t(x int PRIMARY KEY); CREATE TABLE child(x int REFERENCES t ON DELETE CASCADE)`,
		`CREATE TABLE t(x int); CREATE TRIGGER trg BEFORE INSERT ON t FOR EACH ROW EXECUTE FUNCTION f()`,
	} {
		q := "UPDATE t SET x=0"
		if r := CheckDML(context.Background(), DMLRequest{DDL: ddl, Q1: q, Q2: q}); r.Verdict != VerdictUnsupported {
			t.Errorf("expected unsupported schema %q: %+v", ddl, r)
		}
	}
}

func TestDMLValidation(t *testing.T) {
	q := "DELETE FROM t"
	for _, req := range []DMLRequest{
		{DDL: dmlDDL, Q1: q, Q2: q, LiveValidator: alwaysSpuriousValidator{}},
		{DDL: dmlDDL, Q1: q, Q2: q, ValidateDSN: "never-connect"},
		{DDL: dmlDDL, Q1: q, Q2: "DELETE FROM t LIMIT 1", Dialect: dialect.MySQL},
		{DDL: dmlDDL, Q1: q, Q2: "DELETE FROM sink"},
	} {
		if r := CheckDML(context.Background(), req); r.Verdict != VerdictUnsupported {
			t.Errorf("expected unsupported request: %+v", r)
		}
	}
	for _, req := range []DMLRequest{
		{Q1: q, Q2: q},
		{DDL: dmlDDL, Q1: q, Q2: "DELETE FROM"},
		{DDL: dmlDDL, Q1: q, Q2: "DELETE FROM t; DELETE FROM t"},
		{DDL: dmlDDL, Q1: "DELETE FROM typo", Q2: q},
	} {
		if r := CheckDML(context.Background(), req); r.Verdict != VerdictInvalidQuery {
			t.Errorf("expected invalid request: %+v", r)
		}
	}
	s := &schema.Schema{Tables: []schema.Table{{Name: "t", Columns: []schema.Column{{Name: "x", Type: schema.TypeInt}}}}}
	r := CheckDML(context.Background(), DMLRequest{Schema: s, Q1: q, Q2: q, StaticOnly: true})
	if r.Verdict != VerdictEquivalent || len(s.Constraints) > 0 {
		t.Fatalf("expected an unchanged schema and a canonical same-state result: %+v, %+v", s, r)
	}
}

func TestMySQLState(t *testing.T) {
	skipIfNoZ3(t)
	for _, tc := range []struct {
		a, b      string
		different bool
	}{
		{"UPDATE t SET x=1 WHERE x>1", "UPDATE t SET x=1 WHERE 1<x", false},
		{"DELETE FROM t WHERE x=1", "DELETE FROM t WHERE x<>1", true},
		{"INSERT INTO t(x,y) VALUES (1,2)", "INSERT INTO t(y,x) VALUES (2,1)", false},
	} {
		r := CheckDML(t.Context(), DMLRequest{Dialect: dialect.MySQL, DDL: "CREATE TABLE t(x INT, y INT)", Q1: tc.a, Q2: tc.b})
		if r.Scope != "dml_state" || r.Verdict != VerdictNotEquivalent && r.Verdict != VerdictEquivalent && r.Verdict != VerdictEquivalentBounded || (r.Verdict == VerdictNotEquivalent) != tc.different {
			t.Fatalf("%s: %+v", tc.a, r)
		}
	}
}
