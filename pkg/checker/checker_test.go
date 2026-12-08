package checker_test

import (
	"context"
	"strings"
	"testing"
	"time"

	"sqleql/pkg/checker"
	"sqleql/pkg/dialect"
)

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
		if res.NextAction != checker.ActionAcceptRewrite {
			t.Fatalf("expected ActionAcceptRewrite, got %s", res.NextAction)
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

	t.Run("unsupported_pg18_feature_fast_fail", func(t *testing.T) {
		res := checker.Check(context.Background(), checker.Request{
			Dialect:  dialect.Postgres,
			DDL:      pgDDL,
			Q1:       `SELECT id, ROW_NUMBER() OVER (PARTITION BY customer_id ORDER BY total DESC) FROM orders`,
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
