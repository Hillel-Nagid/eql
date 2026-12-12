package checker

import (
	"encoding/json"
	"os"
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/validator"
)

func TestDecimalDomainsStayExact(t *testing.T) {
	skipIfNoZ3(t)
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		r := Check(t.Context(), Request{
			Dialect: d, DDL: `CREATE TABLE t(x DECIMAL(20,2) NOT NULL CHECK (x=9007199254740993.00))`,
			Q1: `SELECT x FROM t`, Q2: `SELECT x FROM t WHERE x=9007199254740992.00`, StrictNumeric: true, MaxBound: 1,
		})
		if r.Verdict != VerdictNotEquivalent {
			t.Fatalf("%s: %+v", d, r)
		}
		req := Request{Dialect: d, DDL: `CREATE TABLE t(x DECIMAL(20,2))`, Q1: `SELECT x FROM t WHERE x=:x`, Q2: `SELECT x FROM t WHERE x=9007199254740993.00`, MaxBound: 1,
			ParameterContract: &ParameterContract{Parameters: map[string]ParameterSpec{"x": {Type: "DECIMAL(20,2)", Nullable: new(false), Enum: []any{json.Number("9007199254740993.00")}}}},
		}
		if r = Check(t.Context(), req); r.Verdict != VerdictEquivalentBounded {
			t.Fatalf("%s: %+v", d, r)
		}
		req.ParameterContract.Parameters["x"] = ParameterSpec{Type: "DECIMAL(20,2)", Nullable: new(false), Enum: []any{json.Number("1.234")}}
		if r = Check(t.Context(), req); r.Verdict != VerdictInvalidQuery {
			t.Fatalf("impossible typed domain %s: %+v", d, r)
		}
	}
}

func TestCandidateReplay(t *testing.T) {
	skipIfNoZ3(t)
	for _, db := range []struct {
		d           dialect.Dialect
		env, marker string
	}{{dialect.Postgres, "EQL_TEST_POSTGRES_DSN", "$1"}, {dialect.MySQL, "EQL_TEST_MYSQL_DSN", "?"}} {
		t.Run(string(db.d), func(t *testing.T) {
			dsn := os.Getenv(db.env)
			if dsn == "" {
				t.Skip("requires a disposable engine")
			}
			req := Request{Dialect: db.d, DDL: "CREATE TABLE t(id INT PRIMARY KEY CHECK(id=1))",
				Q1: "SELECT id FROM t WHERE id=" + db.marker, Q2: "SELECT id FROM t WHERE id<>" + db.marker, ValidateDSN: dsn}
			r := Check(t.Context(), req)
			if r.Verdict != VerdictNotEquivalent || r.CounterexampleState != "confirmed" || r.Counterexample.Fixture == nil || r.CEGARFilteredCount != 0 {
				t.Fatalf("%+v", r)
			}
			out, err := Replay(t.Context(), validator.NewSQLValidator(dsn), *r.Counterexample.Fixture)
			if err != nil || !out.Confirmed {
				t.Fatalf("%+v: %v", out, err)
			}
			req.Q1, req.Q2, req.Bindings = "SELECT id FROM t WHERE id=:input", "SELECT id FROM t WHERE id<>:candidate", map[string]string{"candidate": "input"}
			if r = Check(t.Context(), req); r.CounterexampleState != "confirmed" {
				t.Fatalf("remapped input: %+v", r)
			}
		})
	}
}

func TestSolverScope(t *testing.T) {
	req := Request{DDL: "CREATE TABLE t(id INT PRIMARY KEY)", Q1: "SELECT id FROM t", Q2: "SELECT id FROM t WHERE id IS NOT NULL", StaticOnly: true}
	r := Check(t.Context(), req)
	if r.Inspection == nil || r.Inspection.EstimatedCost < 1 {
		t.Fatal(r)
	}
	req.StaticOnly, req.MaxEncodingCost = false, 1
	if r = Check(t.Context(), req); r.Verdict != VerdictUnknown || len(r.Bounds) == 0 || r.Bounds[0].EncodingCost <= 1 {
		t.Fatal(r)
	}
	req.TableBounds, req.Q2 = map[string]int{"typo": 0}, req.Q1
	if r = Check(t.Context(), req); r.Verdict != VerdictInvalidQuery {
		t.Fatal(r)
	}
	req.TableBounds, req.MaxEncodingCost, req.Q2 = map[string]int{"t": 0}, 0, "SELECT id FROM t WHERE FALSE"
	skipIfNoZ3(t)
	if r = Check(t.Context(), req); r.Verdict != VerdictEquivalentBounded || r.NextAction != ActionDifferentialTest {
		t.Fatal(r)
	}
}

func TestNoTableOnlyReplayOfParameters(t *testing.T) {
	skipIfNoZ3(t)
	r := Check(t.Context(), Request{DDL: "CREATE TABLE t(id INT)", Q1: "SELECT id FROM t WHERE id=$1", Q2: "SELECT id FROM t WHERE FALSE", LiveValidator: alwaysSpuriousValidator{}})
	if r.Verdict != VerdictUnknown || r.CounterexampleState != "inconclusive" || r.CEGARFilteredCount != 0 {
		t.Fatal(r)
	}
}

func TestSeparateSQLTypesWithTheSameSMTSort(t *testing.T) {
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		for _, a := range []string{"SELECT 'abc'", "SELECT DATE '1970-01-02'"} {
			r := Check(t.Context(), Request{Dialect: d, DDL: "CREATE TABLE t(id int PRIMARY KEY)", Q1: a, Q2: "SELECT 1"})
			if r.Verdict != VerdictUnsupported {
				t.Fatalf("%s %s: %+v", d, a, r)
			}
		}
	}
}
