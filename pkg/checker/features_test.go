package checker

import (
	"context"
	"os/exec"
	"strings"
	"testing"
	"time"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
	"eql/pkg/schema"
	"eql/pkg/smt"
	"eql/pkg/validator"
)

func skipIfNoZ3(t *testing.T) {
	t.Helper()
	if _, err := exec.LookPath("z3"); err != nil {
		t.Skip("z3 binary not found on PATH")
	}
}

// alwaysSpuriousValidator simulates a live DB that always disagrees with Z3's counterexample,
// triggering CEGAR exhaustion so we can verify soundness (must return UNKNOWN, never EQUIVALENT_BOUNDED).
type alwaysSpuriousValidator struct{}

func (alwaysSpuriousValidator) Validate(_ context.Context, _ dialect.Dialect, _ string, _ *schema.Schema, _, _ string, _ []smt.CounterexampleTable, _ bool) (validator.Outcome, error) {
	return validator.Outcome{
		Confirmed:  false,
		DiffReason: "live DB returned identical results",
	}, nil
}

func TestCEGARExhaustionReturnsUnknownNotEquivalent(t *testing.T) {
	skipIfNoZ3(t)
	ddl := `CREATE TABLE t (id INT PRIMARY KEY, x INT NOT NULL);`
	res := Check(context.Background(), Request{
		Dialect:        dialect.Postgres,
		DDL:            ddl,
		Q1:             `SELECT id FROM t WHERE x > 0`,
		Q2:             `SELECT id FROM t WHERE x > 1`,
		MaxBound:       2,
		MaxCEGARRounds: 2,
		TimeoutPerN:    5 * time.Second,
		LiveValidator:  alwaysSpuriousValidator{},
	})
	if res.Verdict != VerdictUnknown {
		t.Fatalf("expected VerdictUnknown on CEGAR exhaustion (never false EQUIVALENT_BOUNDED), got %s: %s", res.Verdict, res.Summary)
	}
	if res.NextAction != ActionRetryOrFallback {
		t.Fatalf("expected ActionRetryOrFallback, got %s", res.NextAction)
	}
}

func TestTimestampMicrosecondOrdering(t *testing.T) {
	skipIfNoZ3(t)
	ddl := `
CREATE TABLE tx (
	id BIGINT PRIMARY KEY,
	account_id BIGINT NOT NULL,
	created_at TIMESTAMP NOT NULL
);`

	// Equivalent range rewrite with explicit TIMESTAMP cast (Wittix Rank #1 slow-query pattern).
	res := Check(context.Background(), Request{
		Dialect:     dialect.Postgres,
		DDL:         ddl,
		Q1:          `SELECT id FROM tx WHERE created_at >= '2022-01-02 00:00:00' AND created_at < '2026-08-06 23:59:59'`,
		Q2:          `SELECT id FROM tx WHERE created_at >= TIMESTAMP '2022-01-02 00:00:00' AND created_at < TIMESTAMP '2026-08-06 23:59:59'`,
		MaxBound:    3,
		TimeoutPerN: 5 * time.Second,
	})
	if res.Verdict != VerdictEquivalent && res.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected equivalent timestamp range, got %s: %s", res.Verdict, res.Summary)
	}

	// Same calendar date, different time-of-day: must be REFUTED (proving sub-day microsecond resolution!).
	res = Check(context.Background(), Request{
		Dialect:     dialect.Postgres,
		DDL:         ddl,
		Q1:          `SELECT id FROM tx WHERE created_at >= '2022-01-02 00:00:00' AND created_at < '2022-01-02 12:00:00'`,
		Q2:          `SELECT id FROM tx WHERE created_at >= '2022-01-02 00:00:00' AND created_at < '2022-01-02 23:59:59'`,
		MaxBound:    2,
		TimeoutPerN: 5 * time.Second,
	})
	if res.Verdict != VerdictNotEquivalent {
		t.Fatalf("expected NOT_EQUIVALENT for different intra-day timestamps, got %s: %s", res.Verdict, res.Summary)
	}
}

func TestPerColumnCollationAwareness(t *testing.T) {
	skipIfNoZ3(t)

	// MySQL: utf8mb4_bin column is case-sensitive; utf8mb4_0900_ai_ci column is case-insensitive.
	mysqlDDL := `
CREATE TABLE items (
	id INT PRIMARY KEY,
	bin_code VARCHAR(32) COLLATE utf8mb4_bin NOT NULL,
	ci_code VARCHAR(32) COLLATE utf8mb4_0900_ai_ci NOT NULL
);`
	resBin := Check(context.Background(), Request{
		Dialect:     dialect.MySQL,
		DDL:         mysqlDDL,
		Q1:          `SELECT id FROM items WHERE bin_code = 'ABC'`,
		Q2:          `SELECT id FROM items WHERE bin_code = 'abc'`,
		MaxBound:    2,
		TimeoutPerN: 5 * time.Second,
	})
	if resBin.Verdict != VerdictNotEquivalent {
		t.Fatalf("expected NOT_EQUIVALENT for MySQL utf8mb4_bin column, got %s", resBin.Verdict)
	}

	resCI := Check(context.Background(), Request{
		Dialect:     dialect.MySQL,
		DDL:         mysqlDDL,
		Q1:          `SELECT id FROM items WHERE ci_code = 'ABC'`,
		Q2:          `SELECT id FROM items WHERE ci_code = 'abc'`,
		MaxBound:    2,
		TimeoutPerN: 5 * time.Second,
	})
	if resCI.Verdict != VerdictEquivalent && resCI.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected EQUIVALENT for MySQL utf8mb4_0900_ai_ci column, got %s: %s", resCI.Verdict, resCI.Summary)
	}

	// Postgres: CITEXT is case-insensitive, TEXT is case-sensitive.
	pgDDL := `
CREATE TABLE users (
	id INT PRIMARY KEY,
	email CITEXT NOT NULL,
	handle TEXT NOT NULL
);`
	resPGCI := Check(context.Background(), Request{
		Dialect:     dialect.Postgres,
		DDL:         pgDDL,
		Q1:          `SELECT id FROM users WHERE email = 'Alice@Example.com'`,
		Q2:          `SELECT id FROM users WHERE email = 'alice@example.com'`,
		MaxBound:    2,
		TimeoutPerN: 5 * time.Second,
	})
	if resPGCI.Verdict != VerdictEquivalent && resPGCI.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected EQUIVALENT for Postgres CITEXT column, got %s: %s", resPGCI.Verdict, resPGCI.Summary)
	}
	resPGCS := Check(context.Background(), Request{
		Dialect:     dialect.Postgres,
		DDL:         pgDDL,
		Q1:          `SELECT id FROM users WHERE handle = 'Alice'`,
		Q2:          `SELECT id FROM users WHERE handle = 'alice'`,
		MaxBound:    2,
		TimeoutPerN: 5 * time.Second,
	})
	if resPGCS.Verdict != VerdictNotEquivalent {
		t.Fatalf("expected NOT_EQUIVALENT for Postgres TEXT column, got %s", resPGCS.Verdict)
	}
}

func TestHighPrecisionNumericBeyond18Digits(t *testing.T) {
	skipIfNoZ3(t)
	ddl := `
CREATE TABLE ledger (
	id BIGINT PRIMARY KEY,
	amount NUMERIC(24, 8) NOT NULL
);`
	// Under strict-numeric, amount is already constrained to scale 8, so ROUND(amount, 8) == amount.
	resEq := Check(context.Background(), Request{
		Dialect:       dialect.Postgres,
		DDL:           ddl,
		Q1:            `SELECT id, amount FROM ledger`,
		Q2:            `SELECT id, ROUND(amount, 8) FROM ledger`,
		MaxBound:      2,
		StrictNumeric: true,
		TimeoutPerN:   5 * time.Second,
	})
	if resEq.Verdict != VerdictEquivalent && resEq.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected EQUIVALENT for NUMERIC(24,8) ROUND(amount,8), got %s: %s", resEq.Verdict, resEq.Summary)
	}

	// ROUND(amount, 2) loses fractional digits -> NOT_EQUIVALENT!
	resNeq := Check(context.Background(), Request{
		Dialect:       dialect.Postgres,
		DDL:           ddl,
		Q1:            `SELECT id, amount FROM ledger`,
		Q2:            `SELECT id, ROUND(amount, 2) FROM ledger`,
		MaxBound:      2,
		StrictNumeric: true,
		TimeoutPerN:   5 * time.Second,
	})
	if resNeq.Verdict != VerdictNotEquivalent {
		t.Fatalf("expected NOT_EQUIVALENT for NUMERIC(24,8) vs ROUND(amount,2), got %s", resNeq.Verdict)
	}
}

func TestSymbolicParamsSqlcAndOptionalFilters(t *testing.T) {
	skipIfNoZ3(t)
	ddlNotNull := `
CREATE TABLE cards (
	id BIGINT PRIMARY KEY,
	status TEXT NOT NULL,
	card_uuid UUID NOT NULL
);`
	// Optional filter idiom on NOT NULL status: equivalent!
	res := Check(context.Background(), Request{
		Dialect:     dialect.Postgres,
		DDL:         ddlNotNull,
		Q1:          `SELECT id FROM cards WHERE (sqlc.narg(status)::text IS NULL OR status = sqlc.narg(status))`,
		Q2:          `SELECT id FROM cards WHERE status = COALESCE(sqlc.narg(status)::text, status)`,
		MaxBound:    3,
		TimeoutPerN: 5 * time.Second,
	})
	if res.Verdict != VerdictEquivalent && res.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected EQUIVALENT for optional-filter on NOT NULL col, got %s: %s", res.Verdict, res.Summary)
	}

	// Same rewrite on NULLABLE status: NOT_EQUIVALENT when status IS NULL and param IS NULL!
	ddlNullable := `
CREATE TABLE cards (
	id BIGINT PRIMARY KEY,
	status TEXT
);`
	res = Check(context.Background(), Request{
		Dialect:     dialect.Postgres,
		DDL:         ddlNullable,
		Q1:          `SELECT id FROM cards WHERE (sqlc.narg(status)::text IS NULL OR status = sqlc.narg(status))`,
		Q2:          `SELECT id FROM cards WHERE status = COALESCE(sqlc.narg(status)::text, status)`,
		MaxBound:    2,
		TimeoutPerN: 5 * time.Second,
	})
	if res.Verdict != VerdictNotEquivalent {
		t.Fatalf("expected NOT_EQUIVALENT for optional-filter on nullable col, got %s", res.Verdict)
	}
	if res.Counterexample == nil || len(res.Counterexample.Params) == 0 {
		t.Fatalf("expected Counterexample.Params to be populated, got %+v", res.Counterexample)
	}

	// MySQL positional '?' and ':name' parameters.
	resMy := Check(context.Background(), Request{
		Dialect:     dialect.MySQL,
		DDL:         `CREATE TABLE orders (id BIGINT PRIMARY KEY, user_id BIGINT NOT NULL, total INT NOT NULL);`,
		Q1:          `SELECT id FROM orders WHERE user_id = ? AND total >= ?`,
		Q2:          `SELECT id FROM orders WHERE total >= ? AND user_id = ?`,
		MaxBound:    2,
		TimeoutPerN: 5 * time.Second,
	})
	// Note: positional $1 and $2 are swapped in Q2, so NOT_EQUIVALENT!
	if resMy.Verdict != VerdictNotEquivalent {
		t.Fatalf("expected NOT_EQUIVALENT when MySQL ? params are swapped, got %s", resMy.Verdict)
	}

	resMyNamed := Check(context.Background(), Request{
		Dialect:     dialect.MySQL,
		DDL:         `CREATE TABLE orders (id BIGINT PRIMARY KEY, user_id BIGINT NOT NULL, total INT NOT NULL);`,
		Q1:          `SELECT id FROM orders WHERE user_id = :uid AND total >= :min_total`,
		Q2:          `SELECT id FROM orders WHERE total >= :min_total AND user_id = :uid`,
		MaxBound:    2,
		TimeoutPerN: 5 * time.Second,
	})
	if resMyNamed.Verdict != VerdictEquivalent && resMyNamed.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected EQUIVALENT when MySQL :named params are reordered, got %s: %s", resMyNamed.Verdict, resMyNamed.Summary)
	}
}

func TestSymbolicLimitAndArraysAndSelectWithoutFrom(t *testing.T) {
	skipIfNoZ3(t)
	ddl := `
CREATE TABLE tx (
	id BIGINT PRIMARY KEY,
	status TEXT NOT NULL,
	nullable_tag TEXT
);`

	// 1. Symbolic LIMIT $1 OFFSET $2 equivalence and refutation.
	resLimEq := Check(context.Background(), Request{
		Dialect:     dialect.Postgres,
		DDL:         ddl,
		Q1:          `SELECT id FROM tx ORDER BY id LIMIT $1 OFFSET $2`,
		Q2:          `SELECT id FROM tx ORDER BY id ASC LIMIT $1 OFFSET $2`,
		MaxBound:    3,
		TimeoutPerN: 5 * time.Second,
	})
	if resLimEq.Verdict != VerdictEquivalent && resLimEq.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected EQUIVALENT for symbolic LIMIT/OFFSET, got %s: %s", resLimEq.Verdict, resLimEq.Summary)
	}

	resLimNeq := Check(context.Background(), Request{
		Dialect:     dialect.Postgres,
		DDL:         ddl,
		Q1:          `SELECT id FROM tx ORDER BY id LIMIT $1`,
		Q2:          `SELECT id FROM tx ORDER BY id LIMIT $1 OFFSET $2`,
		MaxBound:    2,
		TimeoutPerN: 5 * time.Second,
	})
	if resLimNeq.Verdict != VerdictNotEquivalent {
		t.Fatalf("expected NOT_EQUIVALENT for LIMIT $1 vs LIMIT $1 OFFSET $2, got %s", resLimNeq.Verdict)
	}

	// 2. Symbolic array: cardinality(sqlc.arg(statuses)::text[]) = 0 vs array_length(..., 1) IS NULL.
	resArr := Check(context.Background(), Request{
		Dialect:     dialect.Postgres,
		DDL:         ddl,
		Q1:          `SELECT id FROM tx WHERE (cardinality(sqlc.arg(statuses)::text[]) = 0 OR status = ANY(sqlc.arg(statuses)::text[]))`,
		Q2:          `SELECT id FROM tx WHERE (array_length(sqlc.arg(statuses)::text[], 1) IS NULL OR status = ANY(sqlc.arg(statuses)::text[]))`,
		MaxBound:    3,
		TimeoutPerN: 5 * time.Second,
	})
	if resArr.Verdict != VerdictEquivalent && resArr.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected EQUIVALENT for cardinality=0 vs array_length IS NULL on non-null array, got %s: %s", resArr.Verdict, resArr.Summary)
	}

	// 3. sqlc.slice in MySQL IN (...)
	resSlice := Check(context.Background(), Request{
		Dialect:     dialect.MySQL,
		DDL:         `CREATE TABLE tx (id BIGINT PRIMARY KEY, status VARCHAR(32) NOT NULL);`,
		Q1:          `SELECT id FROM tx WHERE status IN (sqlc.slice('statuses'))`,
		Q2:          `SELECT id FROM tx WHERE status IN (sqlc.slice('statuses')) AND status IS NOT NULL`,
		MaxBound:    3,
		TimeoutPerN: 5 * time.Second,
	})
	if resSlice.Verdict != VerdictEquivalent && resSlice.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected EQUIVALENT for MySQL sqlc.slice, got %s: %s", resSlice.Verdict, resSlice.Summary)
	}

	// 4. SELECT without FROM (both PG and MySQL).
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		resNoFrom := Check(context.Background(), Request{
			Dialect:     d,
			DDL:         `CREATE TABLE tx (id BIGINT PRIMARY KEY, status VARCHAR(32) NOT NULL);`,
			Q1:          `SELECT EXISTS (SELECT 1 FROM tx WHERE status = 'paid')`,
			Q2:          `SELECT COUNT(*) > 0 FROM tx WHERE status = 'paid'`,
			MaxBound:    3,
			TimeoutPerN: 5 * time.Second,
		})
		if resNoFrom.Verdict != VerdictEquivalent && resNoFrom.Verdict != VerdictEquivalentBounded {
			t.Fatalf("[%s] expected EQUIVALENT for SELECT without FROM EXISTS vs COUNT(*)>0, got %s: %s", d, resNoFrom.Verdict, resNoFrom.Summary)
		}
	}
}

func TestUninterpretedFunctionsAndDialectNullPropagation(t *testing.T) {
	skipIfNoZ3(t)
	ddl := `
CREATE TABLE events (
	id BIGINT PRIMARY KEY,
	email TEXT,
	payload JSONB,
	created_at TIMESTAMP NOT NULL
);`

	// Structural CTE / filter pushdown preserving LOWER, LIKE, DATE_TRUNC, and JSONB ->>.
	resEq := Check(context.Background(), Request{
		Dialect: dialect.Postgres,
		DDL:     ddl,
		Q1: `
			WITH base AS (
				SELECT id, LOWER(email) AS le, DATE_TRUNC('day', created_at) AS d, payload->>'kind' AS k
				FROM events
			)
			SELECT id, le, d FROM base WHERE k = 'card' AND le LIKE 'a%'`,
		Q2: `
			SELECT id, LOWER(email) AS le, DATE_TRUNC('day', created_at) AS d
			FROM events
			WHERE payload->>'kind' = 'card' AND LOWER(email) LIKE 'a%'`,
		MaxBound:    3,
		TimeoutPerN: 5 * time.Second,
	})
	if resEq.Verdict != VerdictEquivalent && resEq.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected EQUIVALENT for UF-preserving rewrite, got %s: %s", resEq.Verdict, resEq.Summary)
	}
	foundUFCaveat := false
	for _, c := range resEq.Caveats {
		if c.Code == frontend.CodeUninterpretedFunction {
			foundUFCaveat = true
		}
	}
	if !foundUFCaveat {
		t.Fatalf("expected UNINTERPRETED_FUNCTION_APPROXIMATION caveat, got %+v", resEq.Caveats)
	}

	// Dropping LIKE predicate must still be refuted!
	resDrop := Check(context.Background(), Request{
		Dialect:     dialect.Postgres,
		DDL:         ddl,
		Q1:          `SELECT id FROM events WHERE email LIKE 'a%'`,
		Q2:          `SELECT id FROM events WHERE email IS NOT NULL`,
		MaxBound:    2,
		TimeoutPerN: 5 * time.Second,
	})
	if resDrop.Verdict != VerdictNotEquivalent {
		t.Fatalf("expected NOT_EQUIVALENT when LIKE predicate is dropped, got %s", resDrop.Verdict)
	}

	// Dialect-accurate CONCAT NULL propagation:
	// In MySQL, CONCAT(a, 'x') IS NULL when a IS NULL (strict).
	resMyStrict := Check(context.Background(), Request{
		Dialect:     dialect.MySQL,
		DDL:         `CREATE TABLE t (id INT PRIMARY KEY, a VARCHAR(32));`,
		Q1:          `SELECT id FROM t WHERE CONCAT(a, 'x') IS NULL`,
		Q2:          `SELECT id FROM t WHERE a IS NULL`,
		MaxBound:    2,
		TimeoutPerN: 5 * time.Second,
	})
	if resMyStrict.Verdict != VerdictEquivalent && resMyStrict.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected EQUIVALENT for MySQL strict CONCAT NULL propagation, got %s: %s", resMyStrict.Verdict, resMyStrict.Summary)
	}

	// Volatile functions (NOW(), UUIDV7()) must remain blocked!
	resVol := Check(context.Background(), Request{
		Dialect:     dialect.Postgres,
		DDL:         ddl,
		Q1:          `SELECT id FROM events WHERE created_at < NOW()`,
		Q2:          `SELECT id FROM events WHERE created_at < NOW()`,
		MaxBound:    2,
		TimeoutPerN: 5 * time.Second,
	})
	if resVol.Verdict != VerdictUnsupported {
		t.Fatalf("expected VerdictUnsupported for volatile NOW(), got %s", resVol.Verdict)
	}
}

func TestCheckBatchNPlusOneVerification(t *testing.T) {
	skipIfNoZ3(t)
	pgDDL := `
CREATE TABLE orders (
	id BIGINT PRIMARY KEY,
	user_id BIGINT NOT NULL,
	amount INT NOT NULL
);`

	// 1. Classic N+1 COUNT(*) bug: batch GROUP BY omits users with 0 orders (returns NULL instead of 0).
	resBug := CheckBatch(context.Background(), BatchRequest{
		Dialect:           dialect.Postgres,
		DDL:               pgDDL,
		QPerItem:          `SELECT COUNT(*) FROM orders WHERE user_id = $1`,
		QBatch:            `SELECT user_id, COUNT(*) AS cnt FROM orders WHERE user_id = ANY($1::bigint[]) GROUP BY user_id`,
		BatchKeyColumn:    "user_id",
		BatchParam:        "$1",
		ItemMode:          BatchModeScalarValue,
		MissingKeyDefault: "NULL",
		MaxBound:          3,
		TimeoutPerN:       5 * time.Second,
	})
	if resBug.Verdict != VerdictNotEquivalent {
		t.Fatalf("expected NOT_EQUIVALENT for N+1 COUNT(*) missing COALESCE 0, got %s: %s", resBug.Verdict, resBug.Summary)
	}

	// 2. Fixed N+1 COUNT(*) with MissingKeyDefault: "0" -> EQUIVALENT_BOUNDED!
	resFixed := CheckBatch(context.Background(), BatchRequest{
		Dialect:           dialect.Postgres,
		DDL:               pgDDL,
		QPerItem:          `SELECT COUNT(*) FROM orders WHERE user_id = $1`,
		QBatch:            `SELECT user_id, COUNT(*) AS cnt FROM orders WHERE user_id = ANY($1::bigint[]) GROUP BY user_id`,
		BatchKeyColumn:    "user_id",
		BatchParam:        "$1",
		ItemMode:          BatchModeScalarValue,
		MissingKeyDefault: "0",
		MaxBound:          3,
		TimeoutPerN:       5 * time.Second,
	})
	if resFixed.Verdict != VerdictEquivalent && resFixed.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected EQUIVALENT for N+1 COUNT(*) with default 0, got %s: %s", resFixed.Verdict, resFixed.Summary)
	}

	// 3. first_row duplicate batch key bug (catches silent keyBy / map overwrite!).
	resDup := CheckBatch(context.Background(), BatchRequest{
		Dialect:        dialect.Postgres,
		DDL:            pgDDL,
		QPerItem:       `SELECT amount FROM orders WHERE user_id = $1 ORDER BY id DESC LIMIT 1`,
		QBatch:         `SELECT user_id, amount FROM orders WHERE user_id = ANY($1::bigint[])`,
		BatchKeyColumn: "user_id",
		BatchParam:     "$1",
		ItemMode:       BatchModeFirstRow,
		MaxBound:       3,
		TimeoutPerN:    5 * time.Second,
	})
	if resDup.Verdict != VerdictNotEquivalent || !strings.Contains(resDup.Summary, "duplicate rows") {
		t.Fatalf("expected NOT_EQUIVALENT with duplicate rows warning, got %s: %s", resDup.Verdict, resDup.Summary)
	}

	// 4. all_rows valid rewrite on MySQL 8.0 (exercises MySQL LATERAL join!).
	mysqlDDL := `CREATE TABLE orders (id BIGINT PRIMARY KEY, user_id BIGINT NOT NULL, amount INT NOT NULL);`
	resMyBatch := CheckBatch(context.Background(), BatchRequest{
		Dialect:        dialect.MySQL,
		DDL:            mysqlDDL,
		QPerItem:       `SELECT id, amount FROM orders WHERE user_id = ?`,
		QBatch:         `SELECT user_id, id, amount FROM orders WHERE user_id IN (sqlc.slice('uids'))`,
		BatchKeyColumn: "user_id",
		BatchParam:     "sqlc.slice('uids')",
		ItemMode:       BatchModeAllRows,
		MaxBound:       3,
		TimeoutPerN:    5 * time.Second,
	})
	if resMyBatch.Verdict != VerdictEquivalent && resMyBatch.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected EQUIVALENT for MySQL all_rows batch rewrite, got %s: %s", resMyBatch.Verdict, resMyBatch.Summary)
	}

	// 5. exists_bool valid rewrite.
	resExists := CheckBatch(context.Background(), BatchRequest{
		Dialect:        dialect.Postgres,
		DDL:            pgDDL,
		QPerItem:       `SELECT 1 FROM orders WHERE user_id = $1 AND amount > 100`,
		QBatch:         `SELECT DISTINCT user_id FROM orders WHERE user_id = ANY($1::bigint[]) AND amount > 100`,
		BatchKeyColumn: "user_id",
		BatchParam:     "$1",
		ItemMode:       BatchModeExistsBool,
		MaxBound:       3,
		TimeoutPerN:    5 * time.Second,
	})
	if resExists.Verdict != VerdictEquivalent && resExists.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected EQUIVALENT for exists_bool batch rewrite, got %s: %s", resExists.Verdict, resExists.Summary)
	}
}

func TestCheckFragmentCTEExtractionAndContextDDL(t *testing.T) {
	skipIfNoZ3(t)
	ddl := `
CREATE TABLE accounts (id BIGINT PRIMARY KEY, currency TEXT NOT NULL);
CREATE TABLE tx (id BIGINT PRIMARY KEY, account_id BIGINT NOT NULL, amount INT NOT NULL, voided BOOLEAN NOT NULL);`

	// 1. Extract and verify a single CTE from two larger multi-CTE queries.
	q1 := `
WITH active_tx AS (
	SELECT account_id, amount FROM tx WHERE NOT voided
),
totals AS (
	SELECT account_id, SUM(amount) AS total FROM active_tx GROUP BY account_id
)
SELECT a.id, COALESCE(t.total, 0) FROM accounts a LEFT JOIN totals t ON t.account_id = a.id`

	q2 := `
WITH active_tx AS (
	SELECT account_id, amount FROM tx WHERE voided = FALSE
),
totals AS (
	SELECT account_id, SUM(amount) AS total FROM active_tx GROUP BY account_id
)
SELECT a.id, COALESCE(t.total, 0) FROM accounts a LEFT JOIN totals t ON t.account_id = a.id`

	resCTE := CheckFragment(context.Background(), FragmentRequest{
		Dialect:     dialect.Postgres,
		DDL:         ddl,
		Q1:          q1,
		Q2:          q2,
		TargetCTE:   "totals",
		MaxBound:    3,
		TimeoutPerN: 5 * time.Second,
	})
	if resCTE.Verdict != VerdictEquivalent && resCTE.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected EQUIVALENT for extracted CTE 'totals', got %s: %s", resCTE.Verdict, resCTE.Summary)
	}

	// 2. Standalone fragment verified against virtual ContextDDL representing an upstream CTE.
	resCtx := CheckFragment(context.Background(), FragmentRequest{
		Dialect:     dialect.Postgres,
		DDL:         ddl,
		ContextDDL:  `CREATE TABLE upstream_balances (account_id BIGINT PRIMARY KEY, balance INT NOT NULL);`,
		Q1:          `SELECT a.id, u.balance FROM accounts a JOIN upstream_balances u ON u.account_id = a.id WHERE u.balance > 0`,
		Q2:          `SELECT a.id, u.balance FROM upstream_balances u INNER JOIN accounts a ON a.id = u.account_id WHERE u.balance >= 1`,
		MaxBound:    3,
		TimeoutPerN: 5 * time.Second,
	})
	if resCtx.Verdict != VerdictEquivalent && resCtx.Verdict != VerdictEquivalentBounded {
		t.Fatalf("expected EQUIVALENT for ContextDDL fragment, got %s: %s", resCtx.Verdict, resCtx.Summary)
	}
}
