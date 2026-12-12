package frontend

import (
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/schema"
)

func testSchema(t *testing.T, d dialect.Dialect) *schema.Schema {
	t.Helper()
	var ddl string
	if d == dialect.MySQL {
		ddl = `
			CREATE TABLE users (
				id INT PRIMARY KEY,
				name VARCHAR(100) NOT NULL,
				dept_id INT,
				salary INT NOT NULL
			);
			CREATE TABLE depts (
				id INT PRIMARY KEY,
				title VARCHAR(100) NOT NULL
			);
		`
	} else {
		ddl = `
			CREATE TABLE users (
				id INT PRIMARY KEY,
				name TEXT NOT NULL,
				dept_id INT REFERENCES depts(id),
				salary INT NOT NULL
			);
			CREATE TABLE depts (
				id INT PRIMARY KEY,
				title TEXT NOT NULL
			);
		`
	}
	s, _, err := schema.ParseDDL(d, ddl)
	if err != nil {
		t.Fatalf("ParseDDL failed: %v", err)
	}
	return s
}

func hasCode(issues []Issue, code DiagnosticCode) bool {
	for _, iss := range issues {
		if iss.Code == code {
			return true
		}
	}
	return false
}

func TestStaticSyntaxAndSchemaErrors(t *testing.T) {
	for _, d := range []dialect.Dialect{dialect.MySQL, dialect.Postgres} {
		s := testSchema(t, d)

		// Syntax error
		pa := AnalyzePair(d, "SELECT FROM users", "SELECT id FROM users", s, AnalyzeOptions{MaxBound: 3})
		if pa.CanVerify() || !hasCode(pa.Issues, CodeSyntaxError) {
			t.Fatalf("[%s] expected SYNTAX_ERROR, got issues: %+v", d, pa.Issues)
		}

		// DML rejection
		pa = AnalyzePair(d, "DELETE FROM users WHERE id = 1", "SELECT id FROM users", s, AnalyzeOptions{MaxBound: 3})
		if pa.CanVerify() || !hasCode(pa.Issues, CodeNonQueryStatement) {
			t.Fatalf("[%s] expected NON_QUERY_STATEMENT, got issues: %+v", d, pa.Issues)
		}

		// Unknown table
		pa = AnalyzePair(d, "SELECT id FROM missing_tbl", "SELECT id FROM users", s, AnalyzeOptions{MaxBound: 3})
		if pa.CanVerify() || !hasCode(pa.Issues, CodeUnknownTable) {
			t.Fatalf("[%s] expected UNKNOWN_TABLE, got issues: %+v", d, pa.Issues)
		}

		// Unknown column
		pa = AnalyzePair(d, "SELECT nonexistent FROM users", "SELECT id FROM users", s, AnalyzeOptions{MaxBound: 3})
		if pa.CanVerify() || !hasCode(pa.Issues, CodeUnknownColumn) {
			t.Fatalf("[%s] expected UNKNOWN_COLUMN, got issues: %+v", d, pa.Issues)
		}

		// Column count mismatch
		pa = AnalyzePair(d, "SELECT id FROM users", "SELECT id, name FROM users", s, AnalyzeOptions{MaxBound: 3})
		if pa.CanVerify() || !hasCode(pa.Issues, CodeColumnCountMismatch) {
			t.Fatalf("[%s] expected COLUMN_COUNT_MISMATCH, got issues: %+v", d, pa.Issues)
		}

		// Ambiguous column in join
		pa = AnalyzePair(d,
			"SELECT id FROM users JOIN depts ON users.dept_id = depts.id",
			"SELECT users.id FROM users JOIN depts ON users.dept_id = depts.id",
			s, AnalyzeOptions{MaxBound: 3})
		if pa.CanVerify() || !hasCode(pa.Issues, CodeAmbiguousColumn) {
			t.Fatalf("[%s] expected AMBIGUOUS_COLUMN, got issues: %+v", d, pa.Issues)
		}
	}
}

func TestVeriEQLLimitationsDetection(t *testing.T) {
	for _, d := range []dialect.Dialect{dialect.MySQL, dialect.Postgres} {
		s := testSchema(t, d)

		// Correlated subquery is now supported!
		pa := AnalyzePair(d,
			"SELECT u.id FROM users u WHERE EXISTS (SELECT 1 FROM depts d WHERE d.id = u.dept_id)",
			"SELECT u.id FROM users u JOIN depts d ON d.id = u.dept_id",
			s, AnalyzeOptions{MaxBound: 3})
		if !pa.CanVerify() || !pa.Q1.Profile.HasCorrelatedSubq {
			t.Fatalf("[%s] expected correlated subquery to be supported and flagged, got issues: %+v", d, pa.Issues)
		}

		// Supported window function (ROW_NUMBER) lowers cleanly with ROW_NUMBER ties caveat
		pa = AnalyzePair(d,
			"SELECT id, ROW_NUMBER() OVER (ORDER BY id) FROM users",
			"SELECT id, salary FROM users",
			s, AnalyzeOptions{MaxBound: 3})
		if !pa.CanVerify() || !pa.Q1.Profile.HasWindowFunctions || !hasCode(pa.Issues, CodeWindowTiesCaveat) {
			t.Fatalf("[%s] expected ROW_NUMBER to be supported with caveat, got issues: %+v", d, pa.Issues)
		}

		// LAG also depends on the order of peers.
		pa = AnalyzePair(d,
			"SELECT id, LAG(salary) OVER (ORDER BY id) FROM users",
			"SELECT id, salary FROM users",
			s, AnalyzeOptions{MaxBound: 3})
		if !pa.CanVerify() || !hasCode(pa.Issues, CodeWindowTiesCaveat) {
			t.Fatalf("[%s] expected LAG to be supported with caveat, got issues: %+v", d, pa.Issues)
		}

		// Recursive CTE
		pa = AnalyzePair(d,
			"WITH RECURSIVE r(x) AS (SELECT id FROM users UNION ALL SELECT u.id FROM users u JOIN r ON u.dept_id = r.x) SELECT x FROM r",
			"SELECT id FROM users",
			s, AnalyzeOptions{MaxBound: 3})
		if pa.CanVerify() || !hasCode(pa.Issues, CodeRecursiveCTE) {
			t.Fatalf("[%s] expected RECURSIVE_CTE_UNSUPPORTED, got issues: %+v", d, pa.Issues)
		}

		// LIKE pattern matching is now supported via sound Uninterpreted Functions with a caveat.
		pa = AnalyzePair(d,
			"SELECT id FROM users WHERE name LIKE 'a%'",
			"SELECT id FROM users",
			s, AnalyzeOptions{MaxBound: 3})
		if !pa.CanVerify() || !hasCode(pa.Issues, CodeUninterpretedFunction) {
			t.Fatalf("[%s] expected verifiable with UNINTERPRETED_FUNCTION_APPROXIMATION caveat, got issues: %+v", d, pa.Issues)
		}

		// Small-Scope Hypothesis caveat on LIMIT 5 with maxBound=3
		pa = AnalyzePair(d,
			"SELECT id FROM users ORDER BY id LIMIT 5",
			"SELECT id FROM users ORDER BY id ASC LIMIT 5",
			s, AnalyzeOptions{MaxBound: 3})
		if !pa.CanVerify() {
			t.Fatalf("[%s] expected verifiable with caveat, got issues: %+v", d, pa.Issues)
		}
		if !hasCode(pa.Issues, CodeSmallScopeThreshold) {
			t.Fatalf("[%s] expected SMALL_SCOPE_THRESHOLD caveat, got issues: %+v", d, pa.Issues)
		}
		if pa.RecommendedMinBound != 6 {
			t.Fatalf("[%s] expected RecommendedMinBound=6, got %d", d, pa.RecommendedMinBound)
		}
		if !pa.UseListSemantics {
			t.Fatalf("[%s] expected UseListSemantics=true when both have ORDER BY", d)
		}
	}
}

func TestPostgres18SpecificFeatures(t *testing.T) {
	s := testSchema(t, dialect.Postgres)

	// Supported PG features: IS DISTINCT FROM, ::int cast, NULLS FIRST/LAST, CTE, EXCEPT
	pa := AnalyzePair(dialect.Postgres,
		`WITH high AS (SELECT id, dept_id FROM users WHERE salary::int > 100)
		 SELECT id FROM high WHERE dept_id IS DISTINCT FROM 5 ORDER BY id DESC NULLS LAST`,
		`SELECT id FROM users WHERE salary > 100 AND (dept_id IS NULL OR dept_id <> 5) ORDER BY id DESC NULLS LAST`,
		s, AnalyzeOptions{MaxBound: 3})
	if !pa.CanVerify() {
		t.Fatalf("expected valid PG18 query pair, got blocking issues: %+v", pa.Issues)
	}

	// Unsupported PG18 volatile function uuidv7()
	pa = AnalyzePair(dialect.Postgres,
		"SELECT id, uuidv7() FROM users",
		"SELECT id, name FROM users",
		s, AnalyzeOptions{MaxBound: 3})
	if pa.CanVerify() || !hasCode(pa.Issues, CodeNonDeterministicFunc) {
		t.Fatalf("expected NON_DETERMINISTIC_FUNC for PG18 uuidv7(), got: %+v", pa.Issues)
	}

	// DISTINCT ON retains hidden sort keys and strips the synthetic row number.
	pa = AnalyzePair(dialect.Postgres,
		"SELECT DISTINCT ON (dept_id) id FROM users ORDER BY dept_id, salary DESC",
		"SELECT id FROM users",
		s, AnalyzeOptions{MaxBound: 3})
	if !pa.CanVerify() || !hasCode(pa.Issues, CodeWindowTiesCaveat) || pa.Q1.Profile.OutputColumns != 1 {
		t.Fatalf("expected supported DISTINCT ON with tie caveat, got: %+v", pa.Issues)
	}
	a := AnalyzeSingle(dialect.Postgres, "q", "SELECT DISTINCT ON (dept_id) id FROM users ORDER BY salary, dept_id", s)
	if !a.HasBlocking() || !hasCode(a.Issues, CodeDistinctOn) {
		t.Fatalf("expected rejection of invalid DISTINCT ON order, got: %+v", a.Issues)
	}

	// PG FILTER (WHERE ...) is now automatically desugared into CASE WHEN!
	pa = AnalyzePair(dialect.Postgres,
		"SELECT COUNT(*) FILTER (WHERE salary > 50) FROM users",
		"SELECT COUNT(CASE WHEN salary > 50 THEN 1 END) FROM users",
		s, AnalyzeOptions{MaxBound: 3})
	if !pa.CanVerify() || !pa.StructurallyIdentical {
		t.Fatalf("expected FILTER (WHERE ...) to desugar cleanly and match CASE WHEN canonically, got: %+v", pa.Issues)
	}

	// PG LATERAL join is now supported!
	pa = AnalyzePair(dialect.Postgres,
		"SELECT u.id FROM users u, LATERAL (SELECT d.id FROM depts d WHERE d.id = u.dept_id) sub",
		"SELECT u.id FROM users u JOIN depts d ON d.id = u.dept_id",
		s, AnalyzeOptions{MaxBound: 3})
	if !pa.CanVerify() || !pa.Q1.Profile.HasCorrelatedSubq {
		t.Fatalf("expected LATERAL join to be supported, got: %+v", pa.Issues)
	}

	// Unsupported FETCH FIRST ... WITH TIES
	pa = AnalyzePair(dialect.Postgres,
		"SELECT id FROM users ORDER BY salary DESC FETCH FIRST 2 ROWS WITH TIES",
		"SELECT id FROM users ORDER BY salary DESC LIMIT 2",
		s, AnalyzeOptions{MaxBound: 3})
	if pa.CanVerify() || !hasCode(pa.Issues, CodeWithTiesUnsupported) {
		t.Fatalf("expected WITH_TIES_UNSUPPORTED, got: %+v", pa.Issues)
	}
}
