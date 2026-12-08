package smt_test

import (
	"context"
	"testing"
	"time"

	"sqleql/pkg/dialect"
	"sqleql/pkg/frontend"
	"sqleql/pkg/schema"
	"sqleql/pkg/smt"
)

func runVerify(t *testing.T, d dialect.Dialect, ddl, q1, q2 string, bound int) smt.VerifyOutcome {
	t.Helper()
	s, _, err := schema.ParseDDL(d, ddl)
	if err != nil {
		t.Fatalf("ParseDDL(%s) failed: %v", d, err)
	}
	pa := frontend.AnalyzePair(d, q1, q2, s, frontend.AnalyzeOptions{MaxBound: bound})
	if !pa.CanVerify() {
		t.Fatalf("AnalyzePair failed with blocking issues: %+v", pa.BlockingIssues())
	}
	eng := smt.NewEngine("z3")
	return eng.VerifyAtBound(context.Background(), smt.VerifyRequest{
		Dialect:          d,
		Schema:           s,
		Q1:               pa.Q1.IR,
		Q2:               pa.Q2.IR,
		Bound:            bound,
		UseListSemantics: pa.UseListSemantics,
		Timeout:          10 * time.Second,
	})
}

func TestEquivalentFilterAndJoinRewrites(t *testing.T) {
	ddl := `
		CREATE TABLE emp (
			id INT PRIMARY KEY,
			dept_id INT NOT NULL,
			salary INT NOT NULL
		);
		CREATE TABLE dept (
			id INT PRIMARY KEY,
			active BOOLEAN NOT NULL
		);
	`
	// Predicate pushdown + De Morgan rewrite (Postgres 18)
	res := runVerify(t, dialect.Postgres, ddl,
		`SELECT e.id, e.salary FROM emp e JOIN dept d ON e.dept_id = d.id WHERE d.active = TRUE AND e.salary >= 100`,
		`WITH active_dept AS (SELECT id FROM dept WHERE active IS TRUE)
		 SELECT e.id, e.salary FROM emp e JOIN active_dept ad ON ad.id = e.dept_id WHERE NOT (e.salary < 100)`,
		3,
	)
	if res.Status != smt.StatusUnsat {
		t.Fatalf("expected UNSAT (equivalent), got %s (err=%s ce=%+v)", res.Status, res.ErrMsg, res.Counterexample)
	}
}

func TestNotInNullPitfallAndConstraintFix(t *testing.T) {
	// Classic LLM rewrite trap: converting LEFT JOIN ... IS NULL to NOT IN when subquery column is nullable!
	ddlNullable := `
		CREATE TABLE orders (id INT PRIMARY KEY, cust_id INT NOT NULL);
		CREATE TABLE blocked (id INT PRIMARY KEY, cust_id INT);
	`
	q1 := `SELECT o.id FROM orders o LEFT JOIN blocked b ON o.cust_id = b.cust_id WHERE b.cust_id IS NULL`
	q2 := `SELECT o.id FROM orders o WHERE o.cust_id NOT IN (SELECT b.cust_id FROM blocked b)`

	res := runVerify(t, dialect.Postgres, ddlNullable, q1, q2, 2)
	if res.Status != smt.StatusSat || res.Counterexample == nil {
		t.Fatalf("expected SAT counterexample for nullable NOT IN, got %s", res.Status)
	}
	t.Logf("NOT IN nullable counterexample: %s | tables=%+v", res.Counterexample.DiffSummary, res.Counterexample.Tables)

	// Once blocked.cust_id is NOT NULL, both queries become provably equivalent!
	ddlNotNull := `
		CREATE TABLE orders (id INT PRIMARY KEY, cust_id INT NOT NULL);
		CREATE TABLE blocked (id INT PRIMARY KEY, cust_id INT NOT NULL);
	`
	res2 := runVerify(t, dialect.Postgres, ddlNotNull, q1, q2, 3)
	if res2.Status != smt.StatusUnsat {
		t.Fatalf("expected UNSAT when blocked.cust_id is NOT NULL, got %s (ce=%+v)", res2.Status, res2.Counterexample)
	}
}

func TestEmptyTableZeroToNCardinality(t *testing.T) {
	// Improvement over Python VeriEQL (which forced exactly N rows per table):
	// Global aggregate on an empty table returns 1 row [0], while GROUP BY returns 0 rows!
	ddl := `CREATE TABLE t (id INT PRIMARY KEY, grp INT NOT NULL);`
	q1 := `SELECT COUNT(*) FROM t`
	q2 := `SELECT COUNT(*) FROM t GROUP BY grp`

	res := runVerify(t, dialect.Postgres, ddl, q1, q2, 1)
	if res.Status != smt.StatusSat || res.Counterexample == nil {
		t.Fatalf("expected SAT counterexample (empty table at bound=1), got %s", res.Status)
	}
	if len(res.Counterexample.Tables[0].Rows) != 0 {
		t.Fatalf("expected 0-row empty table counterexample at bound=1, got %+v", res.Counterexample.Tables[0].Rows)
	}
	t.Logf("Empty-table counterexample: %s", res.Counterexample.DiffSummary)
}

func TestDialectOrderByNullsSemantics(t *testing.T) {
	ddlPG := `CREATE TABLE items (id INT PRIMARY KEY, score INT);`
	// In PostgreSQL: ASC defaults to NULLS LAST, so ASC vs ASC NULLS FIRST are NOT equivalent!
	resPG := runVerify(t, dialect.Postgres, ddlPG,
		`SELECT id, score FROM items ORDER BY score ASC, id ASC`,
		`SELECT id, score FROM items ORDER BY score ASC NULLS FIRST, id ASC`,
		2,
	)
	if resPG.Status != smt.StatusSat {
		t.Fatalf("expected Postgres ASC vs ASC NULLS FIRST to be SAT (different NULL order), got %s", resPG.Status)
	}
	// Whereas ASC vs ASC NULLS LAST ARE equivalent in PostgreSQL!
	resPGEq := runVerify(t, dialect.Postgres, ddlPG,
		`SELECT id, score FROM items ORDER BY score ASC, id ASC`,
		`SELECT id, score FROM items ORDER BY score ASC NULLS LAST, id ASC`,
		3,
	)
	if resPGEq.Status != smt.StatusUnsat {
		t.Fatalf("expected Postgres ASC vs ASC NULLS LAST to be UNSAT, got %s (ce=%+v)", resPGEq.Status, resPGEq.Counterexample)
	}
}

func TestDialectStringCaseSensitivity(t *testing.T) {
	ddlMySQL := `CREATE TABLE users (id INT PRIMARY KEY, name VARCHAR(50) NOT NULL);`
	ddlPG := `CREATE TABLE users (id INT PRIMARY KEY, name TEXT NOT NULL);`
	q1 := `SELECT id FROM users WHERE name = 'Alice'`
	q2 := `SELECT id FROM users WHERE name = 'alice'`

	// MySQL default collation: case-insensitive -> equivalent!
	resMySQL := runVerify(t, dialect.MySQL, ddlMySQL, q1, q2, 2)
	if resMySQL.Status != smt.StatusUnsat {
		t.Fatalf("expected MySQL case-insensitive string equality to be UNSAT, got %s", resMySQL.Status)
	}

	// PostgreSQL: case-sensitive -> NOT equivalent!
	resPG := runVerify(t, dialect.Postgres, ddlPG, q1, q2, 2)
	if resPG.Status != smt.StatusSat {
		t.Fatalf("expected Postgres case-sensitive string equality to be SAT, got %s", resPG.Status)
	}
}

func TestUnionDistinctAndLimitOffset(t *testing.T) {
	ddl := `CREATE TABLE t (id INT PRIMARY KEY, v INT NOT NULL);`

	// UNION vs UNION ALL differ when duplicate values exist.
	resUnion := runVerify(t, dialect.Postgres, ddl,
		`SELECT v FROM t UNION SELECT v FROM t`,
		`SELECT v FROM t UNION ALL SELECT v FROM t`,
		2,
	)
	if resUnion.Status != smt.StatusSat {
		t.Fatalf("expected UNION vs UNION ALL to be SAT, got %s", resUnion.Status)
	}

	// LIMIT 1 OFFSET 1 vs LIMIT 1 OFFSET 0 must differ (fixes Python VeriEQL dropped-offset bug).
	resOff := runVerify(t, dialect.Postgres, ddl,
		`SELECT id FROM t ORDER BY id ASC LIMIT 1 OFFSET 1`,
		`SELECT id FROM t ORDER BY id ASC LIMIT 1 OFFSET 0`,
		2,
	)
	if resOff.Status != smt.StatusSat {
		t.Fatalf("expected LIMIT 1 OFFSET 1 vs OFFSET 0 to be SAT, got %s", resOff.Status)
	}

	// Equivalent pagination rewrite: Postgres FETCH NEXT 1 ROW ONLY OFFSET 1 vs LIMIT 1 OFFSET 1.
	resOffEq := runVerify(t, dialect.Postgres, ddl,
		`SELECT id FROM t ORDER BY id ASC LIMIT 1 OFFSET 1`,
		`SELECT id FROM t ORDER BY id ASC OFFSET 1 FETCH NEXT 1 ROW ONLY`,
		3,
	)
	if resOffEq.Status != smt.StatusUnsat {
		t.Fatalf("expected LIMIT 1 OFFSET 1 vs FETCH NEXT 1 OFFSET 1 to be UNSAT, got %s", resOffEq.Status)
	}
}

func TestIntegrityConstraintsAndPG18NotEnforced(t *testing.T) {
	// 1. Enforced FK + NOT NULL makes LEFT JOIN equivalent to INNER JOIN.
	ddlEnforced := `
		CREATE TABLE depts (id INT PRIMARY KEY);
		CREATE TABLE emps (id INT PRIMARY KEY, dept_id INT NOT NULL REFERENCES depts(id));
	`
	q1 := `SELECT e.id, e.dept_id FROM emps e LEFT JOIN depts d ON e.dept_id = d.id`
	q2 := `SELECT e.id, e.dept_id FROM emps e INNER JOIN depts d ON e.dept_id = d.id`

	resEnf := runVerify(t, dialect.Postgres, ddlEnforced, q1, q2, 3)
	if resEnf.Status != smt.StatusUnsat {
		t.Fatalf("expected UNSAT with enforced FK + NOT NULL, got %s (ce=%+v)", resEnf.Status, resEnf.Counterexample)
	}

	// 2. PostgreSQL 18 NOT ENFORCED FK: must NOT assume FK holds, so counterexample IS found!
	ddlNotEnforced := `
		CREATE TABLE depts (id INT PRIMARY KEY);
		CREATE TABLE emps (
			id INT PRIMARY KEY,
			dept_id INT NOT NULL,
			CONSTRAINT fk_dept FOREIGN KEY (dept_id) REFERENCES depts(id) NOT ENFORCED
		);
	`
	resNotEnf := runVerify(t, dialect.Postgres, ddlNotEnforced, q1, q2, 2)
	if resNotEnf.Status != smt.StatusSat {
		t.Fatalf("expected SAT when PG18 FK is NOT ENFORCED, got %s", resNotEnf.Status)
	}

	// 3. CHECK constraint makes ABS(salary) == salary equivalent!
	ddlCheck := `CREATE TABLE emps (id INT PRIMARY KEY, salary INT NOT NULL CHECK (salary >= 0));`
	resChk := runVerify(t, dialect.Postgres, ddlCheck,
		`SELECT id, ABS(salary) FROM emps`,
		`SELECT id, salary FROM emps`,
		3,
	)
	if resChk.Status != smt.StatusUnsat {
		t.Fatalf("expected UNSAT with CHECK (salary >= 0), got %s (ce=%+v)", resChk.Status, resChk.Counterexample)
	}

	// 4. PG15+ UNIQUE NULLS NOT DISTINCT vs standard UNIQUE.
	qDistinct := `SELECT code FROM items`
	qUnique := `SELECT DISTINCT code FROM items`

	ddlStdUnique := `CREATE TABLE items (id INT PRIMARY KEY, code INT UNIQUE);`
	resStdU := runVerify(t, dialect.Postgres, ddlStdUnique, qDistinct, qUnique, 2)
	if resStdU.Status != smt.StatusSat {
		t.Fatalf("expected SAT for standard UNIQUE (allows duplicate NULLs), got %s", resStdU.Status)
	}

	ddlNullsNotDist := `CREATE TABLE items (id INT PRIMARY KEY, code INT UNIQUE NULLS NOT DISTINCT);`
	resNND := runVerify(t, dialect.Postgres, ddlNullsNotDist, qDistinct, qUnique, 3)
	if resNND.Status != smt.StatusUnsat {
		t.Fatalf("expected UNSAT for UNIQUE NULLS NOT DISTINCT, got %s (ce=%+v)", resNND.Status, resNND.Counterexample)
	}
}

func TestAggregatesGroupByHavingAndDistinct(t *testing.T) {
	ddl := `
		CREATE TABLE sales (
			id INT PRIMARY KEY,
			store_id INT NOT NULL,
			amount INT NOT NULL
		);
	`
	// Equivalent rewrite: HAVING SUM(amount) > 100 vs outer WHERE on CTE
	res := runVerify(t, dialect.Postgres, ddl,
		`SELECT store_id, SUM(amount) AS total FROM sales GROUP BY store_id HAVING SUM(amount) > 100`,
		`WITH agg AS (SELECT store_id, SUM(amount) AS total FROM sales GROUP BY store_id)
		 SELECT store_id, total FROM agg WHERE total > 100`,
		3,
	)
	if res.Status != smt.StatusUnsat {
		t.Fatalf("expected UNSAT for HAVING vs CTE WHERE rewrite, got %s (ce=%+v)", res.Status, res.Counterexample)
	}

	// Non-equivalent bug: AVG(amount) vs SUM(amount)/COUNT(*) when amount is nullable!
	ddlNullable := `CREATE TABLE sales (id INT PRIMARY KEY, store_id INT NOT NULL, amount INT);`
	resBug := runVerify(t, dialect.Postgres, ddlNullable,
		`SELECT store_id, AVG(amount) FROM sales GROUP BY store_id`,
		`SELECT store_id, CAST(SUM(amount) AS DOUBLE PRECISION) / COUNT(*) FROM sales GROUP BY store_id`,
		2,
	)
	if resBug.Status != smt.StatusSat {
		t.Fatalf("expected SAT for AVG(nullable) vs SUM/COUNT(*), got %s", resBug.Status)
	}
	t.Logf("AVG vs SUM/COUNT(*) counterexample: %s", resBug.Counterexample.DiffSummary)
}
