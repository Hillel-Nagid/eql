package schema

import (
	"testing"

	"eql/pkg/dialect"
)

func countConstraints(s *Schema, table string, kind ConstraintKind) int {
	n := 0
	for _, c := range s.Constraints {
		if c.Table == table && c.Kind == kind {
			n++
		}
	}
	return n
}

func TestPostgresAlterTableUniqueIndexAndCollation(t *testing.T) {
	ddl := `
SET statement_timeout = 0;
SELECT pg_catalog.set_config('search_path', '', false);
CREATE EXTENSION IF NOT EXISTS pgcrypto;

CREATE TABLE accounts (
	id BIGINT NOT NULL,
	email CITEXT NOT NULL,
	code TEXT COLLATE "C" NOT NULL,
	balance NUMERIC(24, 8) DEFAULT 0,
	tenant_id BIGINT
);

ALTER TABLE ONLY public.accounts
	ADD CONSTRAINT accounts_pkey PRIMARY KEY (id);

ALTER TABLE public.accounts
	ADD CONSTRAINT accounts_code_key UNIQUE (code);

ALTER TABLE public.accounts
	ADD CONSTRAINT accounts_balance_check CHECK (balance >= 0);

ALTER TABLE public.accounts
	ALTER COLUMN tenant_id SET NOT NULL;

ALTER TABLE public.accounts
	ADD COLUMN status VARCHAR(32) NOT NULL;

CREATE UNIQUE INDEX idx_accounts_tenant_email ON public.accounts (tenant_id, email);
CREATE UNIQUE INDEX idx_accounts_partial ON public.accounts (code) WHERE status = 'active';

COMMENT ON TABLE public.accounts IS 'financial accounts';
`
	s, warnings, err := ParseDDL(dialect.Postgres, ddl)
	if err != nil {
		t.Fatalf("ParseDDL failed: %v (warnings=%v)", err, warnings)
	}
	tbl, ok := s.TableByName("accounts")
	if !ok {
		t.Fatalf("expected table accounts")
	}
	if n := countConstraints(s, "accounts", ConstraintPrimaryKey); n != 1 {
		t.Fatalf("expected 1 PK constraint, got %d (%+v)", n, s.Constraints)
	}
	if n := countConstraints(s, "accounts", ConstraintCheck); n != 1 {
		t.Fatalf("expected 1 CHECK constraint, got %d (%+v)", n, s.Constraints)
	}
	// Expect 2 unique constraints: accounts_code_key + non-partial unique index idx_accounts_tenant_email.
	// Partial unique index must NOT be added as an unconditional unique constraint.
	if n := countConstraints(s, "accounts", ConstraintUnique); n != 2 {
		t.Fatalf("expected 2 unique constraints (excluding partial index), got %d (%+v)", n, s.Constraints)
	}
	tenantCol, _, ok := tbl.ColumnByName("tenant_id")
	if !ok || tenantCol.Nullable {
		t.Fatalf("expected tenant_id NOT NULL after ALTER COLUMN SET NOT NULL, got %+v", tenantCol)
	}
	statusCol, _, ok := tbl.ColumnByName("status")
	if !ok || statusCol.Nullable {
		t.Fatalf("expected added column status NOT NULL, got %+v", statusCol)
	}
	emailCol, _, _ := tbl.ColumnByName("email")
	if emailCol.IsCaseSensitive(dialect.Postgres) {
		t.Fatalf("expected CITEXT column email to be case-insensitive in Postgres")
	}
	codeCol, _, _ := tbl.ColumnByName("code")
	if !codeCol.IsCaseSensitive(dialect.Postgres) {
		t.Fatalf("expected TEXT COLLATE C column code to be case-sensitive")
	}
	balCol, _, _ := tbl.ColumnByName("balance")
	if balCol.Precision != 24 || balCol.Scale != 8 {
		t.Fatalf("expected NUMERIC(24,8), got precision=%d scale=%d", balCol.Precision, balCol.Scale)
	}
}

func TestMySQLCollationAndAlterTable(t *testing.T) {
	ddl := `
SET NAMES utf8mb4;
CREATE TABLE users (
	id BIGINT NOT NULL AUTO_INCREMENT,
	email VARCHAR(255) NOT NULL,
	api_token VARCHAR(64) COLLATE utf8mb4_bin NOT NULL,
	PRIMARY KEY (id)
) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4 COLLATE=utf8mb4_0900_ai_ci;

ALTER TABLE users ADD CONSTRAINT uq_users_email UNIQUE (email);
CREATE UNIQUE INDEX idx_users_token ON users (api_token);
`
	s, warnings, err := ParseDDL(dialect.MySQL, ddl)
	if err != nil {
		t.Fatalf("ParseDDL failed: %v (warnings=%v)", err, warnings)
	}
	tbl, ok := s.TableByName("users")
	if !ok {
		t.Fatalf("expected table users")
	}
	emailCol, _, _ := tbl.ColumnByName("email")
	if emailCol.IsCaseSensitive(dialect.MySQL) {
		t.Fatalf("expected utf8mb4_0900_ai_ci email to be case-insensitive")
	}
	tokenCol, _, _ := tbl.ColumnByName("api_token")
	if !tokenCol.IsCaseSensitive(dialect.MySQL) {
		t.Fatalf("expected utf8mb4_bin api_token to be case-sensitive")
	}
	if n := countConstraints(s, "users", ConstraintUnique); n != 2 {
		t.Fatalf("expected 2 unique constraints, got %d (%+v)", n, s.Constraints)
	}
}
