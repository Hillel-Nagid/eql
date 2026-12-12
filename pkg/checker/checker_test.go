package checker_test

import (
	"context"
	"strings"
	"testing"
	"time"

	"eql/pkg/checker"
	"eql/pkg/dialect"
	"eql/pkg/schema"
	"eql/pkg/smt"
	"eql/pkg/validator"
)

type mockLiveValidator struct {
	calls int
	fn    func(call int, tables []smt.CounterexampleTable) validator.Outcome
}

func (m *mockLiveValidator) Validate(_ context.Context, _ dialect.Dialect, _ string, _ *schema.Schema, _, _ string, tables []smt.CounterexampleTable, _ bool) (validator.Outcome, error) {
	m.calls++
	return m.fn(m.calls, tables), nil
}

func TestCheckerEndToEndLLMLoop(t *testing.T) {
	pgDDL := `
		CREATE TABLE orders (
			id BIGINT PRIMARY KEY,
			customer_id BIGINT NOT NULL,
			status TEXT NOT NULL,
			total INT NOT NULL CHECK (total >= 0)
		);
		CREATE TABLE vip_customers (
			id BIGINT PRIMARY KEY
		);
	`

	t.Run("canonical_fast_path", func(t *testing.T) {
		res := checker.Check(context.Background(), checker.Request{
			Dialect:  dialect.Postgres,
			DDL:      pgDDL,
			Q1:       `SELECT id, total FROM orders WHERE status = 'paid'`,
			Q2:       `SELECT o.id, o.total FROM orders AS o WHERE o.status = 'paid'`,
			MaxBound: 3,
		})
		if res.Verdict != checker.VerdictEquivalent || res.Method != "canonical_ir" {
			t.Fatalf("expected canonical_ir EQUIVALENT, got %+v", res)
		}
	})

	t.Run("bounded_equivalent_cte_rewrite", func(t *testing.T) {
		res := checker.Check(context.Background(), checker.Request{
			Dialect:  dialect.Postgres,
			DDL:      pgDDL,
			Q1:       `SELECT o.id, o.total FROM orders o WHERE o.customer_id IN (SELECT id FROM vip_customers) AND o.total > 50`,
			Q2:       `WITH v AS (SELECT id FROM vip_customers) SELECT o.id, o.total FROM orders o JOIN v ON o.customer_id = v.id WHERE o.total > 50`,
			MaxBound: 3,
		})
		if res.Verdict != checker.VerdictEquivalentBounded || res.VerifiedBound != 3 {
			t.Fatalf("expected EQUIVALENT_BOUNDED at bound 3, got %+v", res)
		}
		if res.NextAction != checker.ActionBenchmark || res.SafeToAutoAccept {
			t.Fatalf("expected a separate performance check, got %s", res.NextAction)
		}
	})

	t.Run("minimal_counterexample_on_broken_optimization", func(t *testing.T) {
		// LLM mistakenly drops DISTINCT when rewriting IN -> JOIN against a non-unique column.
		ddl := `
			CREATE TABLE orders (id INT PRIMARY KEY, cust_id INT NOT NULL);
			CREATE TABLE tags (id INT PRIMARY KEY, cust_id INT NOT NULL);
		`
		res := checker.Check(context.Background(), checker.Request{
			Dialect:  dialect.Postgres,
			DDL:      ddl,
			Q1:       `SELECT o.id FROM orders o WHERE o.cust_id IN (SELECT t.cust_id FROM tags t)`,
			Q2:       `SELECT o.id FROM orders o JOIN tags t ON o.cust_id = t.cust_id`,
			MaxBound: 3,
		})
		if res.Verdict != checker.VerdictNotEquivalent {
			t.Fatalf("expected NOT_EQUIVALENT, got %+v", res)
		}
		if res.Counterexample == nil || res.Counterexample.Bound != 2 {
			t.Fatalf("expected minimal counterexample at bound=2, got %+v", res.Counterexample)
		}
		compact := res.FormatCompact()
		if !strings.Contains(compact, "VERDICT: NOT_EQUIVALENT") || !strings.Contains(compact, "COUNTEREXAMPLE") {
			t.Fatalf("unexpected compact output:\n%s", compact)
		}
		t.Logf("Compact LLM output:\n%s", compact)
	})

	t.Run("unsupported_pg18_window_lag_fast_fail", func(t *testing.T) {
		// ROW_NUMBER is now supported; LAG/LEAD remain outside the formal subset and fast-fail cleanly.
		res := checker.Check(context.Background(), checker.Request{
			Dialect:  dialect.Postgres,
			DDL:      pgDDL,
			Q1:       `SELECT id, LAG(total) OVER (PARTITION BY customer_id ORDER BY id) FROM orders`,
			Q2:       `SELECT id, total FROM orders`,
			MaxBound: 3,
		})
		if res.Verdict != checker.VerdictUnsupported || res.NextAction != checker.ActionFallbackDBTest {
			t.Fatalf("expected UNSUPPORTED + fallback_to_db_testing, got %+v", res)
		}
	})

	t.Run("mysql_end_to_end_verification", func(t *testing.T) {
		mysqlDDL := `
			CREATE TABLE products (
				id INT PRIMARY KEY AUTO_INCREMENT,
				sku VARCHAR(64) NOT NULL UNIQUE,
				price INT NOT NULL
			);
		`
		res := checker.Check(context.Background(), checker.Request{
			Dialect:     dialect.MySQL,
			DDL:         mysqlDDL,
			Q1:          `SELECT id, price FROM products WHERE sku = 'ABC' AND price >= 10`,
			Q2:          `SELECT id, price FROM products WHERE price >= 10 AND sku = 'abc'`,
			MaxBound:    3,
			TimeoutPerN: 5 * time.Second,
		})
		if res.Verdict != checker.VerdictEquivalentBounded {
			t.Fatalf("expected MySQL case-insensitive equivalent, got %+v", res)
		}
	})
}

func TestAllSixImprovementsEndToEnd(t *testing.T) {
	t.Run("improvement_1_correlated_exists_rewrite", func(t *testing.T) {
		ddl := `
			CREATE TABLE users (id INT PRIMARY KEY, active BOOLEAN NOT NULL);
			CREATE TABLE orders (id INT PRIMARY KEY, user_id INT NOT NULL REFERENCES users(id));
		`
		res := checker.Check(context.Background(), checker.Request{
			Dialect:  dialect.Postgres,
			DDL:      ddl,
			Q1:       `SELECT u.id FROM users u WHERE EXISTS (SELECT 1 FROM orders o WHERE o.user_id = u.id)`,
			Q2:       `SELECT DISTINCT u.id FROM users u JOIN orders o ON o.user_id = u.id`,
			MaxBound: 3,
		})
		if res.Verdict != checker.VerdictEquivalentBounded {
			t.Fatalf("expected correlated EXISTS == DISTINCT JOIN, got %+v", res)
		}
	})

	t.Run("improvement_2_postgres_filter_desugaring", func(t *testing.T) {
		ddl := `CREATE TABLE sales (id INT PRIMARY KEY, dept INT NOT NULL, amt INT NOT NULL);`
		res := checker.Check(context.Background(), checker.Request{
			Dialect:  dialect.Postgres,
			DDL:      ddl,
			Q1:       `SELECT dept, COUNT(*) FILTER (WHERE amt > 0), SUM(amt) FILTER (WHERE amt > 0) FROM sales GROUP BY dept`,
			Q2:       `SELECT dept, COUNT(CASE WHEN amt > 0 THEN 1 END), SUM(CASE WHEN amt > 0 THEN amt END) FROM sales GROUP BY dept`,
			MaxBound: 3,
		})
		if res.Verdict != checker.VerdictEquivalent && res.Verdict != checker.VerdictEquivalentBounded {
			t.Fatalf("expected FILTER desugaring to be equivalent, got %+v", res)
		}
	})

	t.Run("improvement_3_bounded_window_functions", func(t *testing.T) {
		ddl := `CREATE TABLE items (id INT PRIMARY KEY, grp INT NOT NULL, val INT NOT NULL);`
		res := checker.Check(context.Background(), checker.Request{
			Dialect:  dialect.Postgres,
			DDL:      ddl,
			Q1:       `SELECT id, COUNT(*) OVER (PARTITION BY grp) FROM items`,
			Q2:       `SELECT i.id, g.cnt FROM items i JOIN (SELECT grp, COUNT(*) AS cnt FROM items GROUP BY grp) g ON i.grp = g.grp`,
			MaxBound: 3,
		})
		if res.Verdict != checker.VerdictEquivalentBounded {
			t.Fatalf("expected partitioned window COUNT == GROUP BY JOIN, got %+v", res)
		}
	})

	t.Run("improvement_4_auto_bound_catches_limit_4_bug", func(t *testing.T) {
		ddl := `CREATE TABLE t (id INT PRIMARY KEY);`
		// With fixed bound=2, LIMIT 3 vs LIMIT 4 looks equivalent! AutoBound raises effective bound to 4 and catches it!
		res := checker.Check(context.Background(), checker.Request{
			Dialect:      dialect.Postgres,
			DDL:          ddl,
			Q1:           `SELECT id FROM t ORDER BY id LIMIT 3`,
			Q2:           `SELECT id FROM t ORDER BY id LIMIT 4`,
			MaxBound:     2,
			AutoBound:    true,
			AutoBoundCap: 6,
		})
		if !res.AutoBumpedBound || res.EffectiveBound < 4 {
			t.Fatalf("expected AutoBound to raise EffectiveBound >= 4, got %+v", res)
		}
		if res.Verdict != checker.VerdictNotEquivalent || res.Counterexample == nil || res.Counterexample.Bound != 4 {
			t.Fatalf("expected AutoBound to find LIMIT 3 vs 4 counterexample at bound=4, got %+v", res)
		}
	})

	t.Run("improvement_5_cegar_spurious_filtering_and_minimization", func(t *testing.T) {
		ddl := `CREATE TABLE t (id INT PRIMARY KEY, x INT NOT NULL);`
		// Q1 and Q2 differ whenever x == 5 vs x == 6 (lots of counterexamples at bound=1).
		// Mock live validator rejects the first SMT counterexample as spurious, confirms the second!
		mv := &mockLiveValidator{
			fn: func(call int, tables []smt.CounterexampleTable) validator.Outcome {
				if call == 1 {
					return validator.Outcome{Confirmed: false, DiffReason: "spurious approximation"}
				}
				return validator.Outcome{
					Confirmed:  true,
					Q1Rows:     [][]any{{int64(1)}},
					Q2Rows:     [][]any{},
					DiffReason: "live DB confirmed divergence",
				}
			},
		}
		res := checker.Check(context.Background(), checker.Request{
			Dialect:                dialect.Postgres,
			DDL:                    ddl,
			Q1:                     `SELECT id FROM t WHERE x > 0`,
			Q2:                     `SELECT id FROM t WHERE x > 1`,
			MaxBound:               2,
			LiveValidator:          mv,
			MinimizeCounterexample: true,
			MaxCEGARRounds:         3,
		})
		if res.Verdict != checker.VerdictNotEquivalent {
			t.Fatalf("expected NOT_EQUIVALENT after 1 CEGAR round, got %+v", res)
		}
		if res.CEGARFilteredCount != 1 {
			t.Fatalf("expected CEGARFilteredCount=1, got %d", res.CEGARFilteredCount)
		}
		if res.Counterexample == nil || !res.Counterexample.LiveVerified {
			t.Fatalf("expected LiveVerified counterexample, got %+v", res.Counterexample)
		}
	})

	t.Run("improvement_6_strict_numeric_and_overflow_check", func(t *testing.T) {
		ddl := `CREATE TABLE nums (id INT PRIMARY KEY, x SMALLINT NOT NULL);`
		// x + x + x vs 3 * x is identical in pure integer math, wait: x + 1 - 1 vs x overflows SMALLINT when x = 32767!
		res := checker.Check(context.Background(), checker.Request{
			Dialect:       dialect.Postgres,
			DDL:           ddl,
			Q1:            `SELECT id, x + 1 - 1 FROM nums`,
			Q2:            `SELECT id, x FROM nums`,
			MaxBound:      2,
			StrictNumeric: true,
			CheckOverflow: true,
		})
		if res.Verdict != checker.VerdictNotEquivalent || res.Counterexample == nil || !res.Counterexample.Q1Overflow {
			t.Fatalf("expected SMALLINT overflow counterexample, got %+v", res)
		}
		compact := res.FormatCompact()
		if !strings.Contains(compact, "OVERFLOW: q1=true, q2=false") {
			t.Fatalf("expected compact report to display overflow info:\n%s", compact)
		}
	})
}
