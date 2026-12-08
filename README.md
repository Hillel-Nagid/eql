# sqleql

Pure-Go (Go 1.27) bounded SQL equivalence verifier implementing VeriEQL (*OOPSLA'24*) for **PostgreSQL 18** and **MySQL 8.0**, designed for automated LLM SQL query-optimization loops.

## Requirements

- **Go 1.27+** (with CGO enabled for native PostgreSQL 18 `libpg_query` bindings)
- **Z3** (`z3` binary on `PATH`, or pass `--z3 /path/to/z3`)

## Build & Test

```bash
go build -o bin/sqleql ./cmd/sqleql
go test -v ./...
```

## Usage

### Verify two PostgreSQL 18 queries

```bash
./bin/sqleql check \
  --dialect postgres \
  --ddl 'CREATE TABLE orders (id INT PRIMARY KEY, cust_id INT NOT NULL); CREATE TABLE blocked (id INT PRIMARY KEY, cust_id INT);' \
  --q1 'SELECT o.id FROM orders o LEFT JOIN blocked b ON o.cust_id = b.cust_id WHERE b.cust_id IS NULL' \
  --q2 'SELECT o.id FROM orders o WHERE o.cust_id NOT IN (SELECT b.cust_id FROM blocked b)' \
  --bound 3 \
  --format compact
```

### Supported Verification Features & Flags

- **Correlated subqueries & `LATERAL` joins**: correlated `EXISTS`/`NOT EXISTS`, `IN`/`NOT IN`, scalar subqueries, and `LATERAL` joins (`FROM a, LATERAL (...)`, `LEFT/INNER JOIN LATERAL`).
- **PostgreSQL `FILTER (WHERE ...)`**: automatically desugared to `CASE WHEN` aggregates.
- **Bounded window functions**: `ROW_NUMBER`, `RANK`, `DENSE_RANK`, `COUNT`/`SUM`/`AVG`/`MIN`/`MAX` with `PARTITION BY`, `ORDER BY`, named `WINDOW` clauses, and `ROWS`/`RANGE` frames (PostgreSQL 18 & MySQL 8.0).
- **Adaptive cardinality bounds (`--auto-bound`, `--auto-bound-cap`)**: automatically raises the verification bound up to `--auto-bound-cap` (default `6`) when `LIMIT`/`OFFSET`, `HAVING COUNT`, or window frame offsets exceed `--bound`.
- **Live DB counterexample validation & CEGAR (`--validate-dsn`, `--minimize`, `--cegar-rounds`)**: validates SMT counterexamples inside rolled-back temp schemas (PostgreSQL) or session temp tables (MySQL), filters spurious models via blocking clauses, and delta-minimizes confirmed counterexamples.
- **Exact numeric scale & integer overflow (`--strict-numeric`, `--check-overflow`)**: models `NUMERIC(p, s)` scaled-integer grids, `ROUND(x, s)`, `CAST(... AS NUMERIC(p, s) / SMALLINT / INT / BIGINT)`, and detects asymmetric integer arithmetic overflow.

### Fast static pre-check only (syntax, schema, VeriEQL limitations)

```bash
./bin/sqleql inspect \
  --dialect postgres \
  --ddl schema.sql \
  --q1 orig.sql \
  --q2 rewrite.sql \
  --format json
```

### Verify via JSON stdin (ideal for LLM tool-calling loops)

```bash
./bin/sqleql check --stdin <<'EOF'
{
  "dialect": "postgres",
  "ddl": "CREATE TABLE emp (id INT PRIMARY KEY, salary INT NOT NULL CHECK (salary >= 0));",
  "q1": "SELECT id, ABS(salary) FROM emp",
  "q2": "SELECT id, salary FROM emp",
  "max_bound": 3
}
EOF
```

### Parse DDL into normalized JSON schema

```bash
./bin/sqleql parse-ddl --dialect postgres --ddl schema.sql
```
