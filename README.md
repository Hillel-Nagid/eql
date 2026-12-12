# eql

`eql` is a bounded SQL query equivalence verifier written in Go for PostgreSQL 18 and MySQL 8.0, implementing the VeriEQL (*OOPSLA '24*) verification approach. Given a database schema and two SQL queries, it parses both queries with native dialect parsers (`pg_query_go` for PostgreSQL and the TiDB parser for MySQL), runs static schema and semantic validation, lowers them to a canonical intermediate representation, and encodes bounded equivalence checks as SMT-LIB2 constraints solved by Z3.

Within a configurable per-table row bound, `eql` verifies bag or list equivalence with support for:

- **Parameterized & dynamic queries**: positional (`$1`, `?`), named (`:name`), and `sqlc` (`sqlc.arg`, `sqlc.narg`, `sqlc.slice`) parameters, symbolic `LIMIT`/`OFFSET`, symbolic array comparisons (`= ANY($1::T[])`, `<> ALL(...)`, `cardinality`, `array_length`), and `SELECT` without `FROM`.
- **Rich SQL & types**: correlated subqueries, `LATERAL` joins (PostgreSQL & MySQL 8.0), bounded window functions, `FILTER` aggregates, microsecond-precision UTC timestamps, per-column SQL collations (`COLLATE`, `*_bin`, `*_ci`, `CITEXT`), arbitrary-precision fixed-scale `NUMERIC(p, s)` / `DECIMAL(p, s)`, and integer overflow detection.
- **Sound uninterpreted functions**: total deterministic scalar functions and operators (`LOWER`, `TRIM`, `DATE_TRUNC`, `EXTRACT`, `LIKE`/`ILIKE`/`REGEXP`, `||`, JSON/JSONB operators) with dialect-accurate `NULL` propagation, while rejecting volatile/non-deterministic functions (`NOW()`, `RANDOM()`, `UUIDV7()`, etc.).
- **Schema ingestion**: parses full `pg_dump` / `mysqldump` DDL including `ALTER TABLE` constraints/columns and `CREATE UNIQUE INDEX`, or introspects a live PostgreSQL/MySQL database directly via `dump-schema`.
- **N+1 batch & fragment verification**: verifies N+1 loop-to-batched rewrites (including batch key uniqueness checks) via `check-batch`, and isolated CTE or subquery fragments via `check-fragment`.
- **Live CEGAR validation**: optionally confirms and delta-minimizes counterexamples against a live PostgreSQL or MySQL instance (`--validate-dsn`) using ephemeral schemas/databases.

## Requirements

- **Go 1.27+** with **CGO enabled** and a C compiler (required by `pg_query_go/v18` for `libpg_query`)
- **Z3** (`z3` binary on `PATH`, or specified via `--z3`)
- **PostgreSQL 18** or **MySQL 8.0** *(optional)*: only required for live counterexample validation (`--validate-dsn`) or live schema introspection (`dump-schema`)

Alternatively, build and run via the included `Dockerfile` which bundles `eql` and `z3` with no local CGO or Z3 setup.

## Build

Build the CLI binary:

```bash
go build -o bin/eql ./cmd/eql
```

Build the Docker image:

```bash
docker build -t eql .
```

Run the test suite:

```bash
go test ./...
```

## Usage

`eql` provides six subcommands:

- `eql check [flags]`: run static analysis and incremental bounded SMT equivalence verification.
- `eql inspect [flags]`: run static syntax, schema, and supported-subset checks without invoking Z3.
- `eql check-batch [flags]`: verify that replacing an N+1 per-item query with a batched query preserves semantics and key uniqueness.
- `eql check-fragment [flags]`: verify an isolated CTE (extracted from two full `WITH` queries) or subquery fragment against optional virtual context tables.
- `eql parse-ddl [flags]`: parse PostgreSQL or MySQL DDL (`CREATE TABLE`, `ALTER TABLE`, `CREATE UNIQUE INDEX`) into a normalized JSON schema.
- `eql dump-schema [flags]`: introspect a live PostgreSQL or MySQL database into a normalized JSON schema.

Arguments to `--ddl`, `--context-ddl`, `--q1`, `--q2`, `--q-item`, and `--q-batch` accept either an inline SQL string or a path to a `.sql` file.

### Checking query equivalence

```bash
./bin/eql check \
  --dialect postgres \
  --ddl 'CREATE TABLE orders (id INT PRIMARY KEY, cust_id INT NOT NULL); CREATE TABLE blocked (id INT PRIMARY KEY, cust_id INT);' \
  --q1 'SELECT o.id FROM orders o LEFT JOIN blocked b ON o.cust_id = b.cust_id WHERE b.cust_id IS NULL' \
  --q2 'SELECT o.id FROM orders o WHERE o.cust_id NOT IN (SELECT b.cust_id FROM blocked b)' \
  --bound 3 \
  --format compact
```

### Verifying an N+1 to batched SQL rewrite

```bash
./bin/eql check-batch \
  --dialect postgres \
  --ddl 'CREATE TABLE orders (id BIGINT PRIMARY KEY, user_id BIGINT NOT NULL, amount INT NOT NULL);' \
  --q-item 'SELECT COUNT(*) FROM orders WHERE user_id = $1' \
  --q-batch 'SELECT user_id, COUNT(*) AS cnt FROM orders WHERE user_id = ANY($1::bigint[]) GROUP BY user_id' \
  --batch-key user_id \
  --batch-param '$1' \
  --mode scalar_value \
  --missing-default 0 \
  --format compact
```

### Verifying a single CTE or subquery fragment

```bash
./bin/eql check-fragment \
  --dialect postgres \
  --ddl schema.sql \
  --q1 old_report.sql \
  --q2 new_report.sql \
  --cte filtered_transactions \
  --format compact
```

### Introspecting a live database schema

```bash
./bin/eql dump-schema \
  --dialect postgres \
  --dsn 'postgres://user:pass@localhost:5432/mydb?sslmode=disable' \
  --db-schema public > schema.json
```

### Reading JSON requests from stdin

For scripting or programmatic integration, `check`, `inspect`, `check-batch`, and `check-fragment` accept JSON payloads on `stdin`:

```bash
./bin/eql check --stdin <<'EOF'
{
  "dialect": "postgres",
  "ddl": "CREATE TABLE emp (id INT PRIMARY KEY, salary INT NOT NULL CHECK (salary >= 0));",
  "q1": "SELECT id, ABS(salary) FROM emp",
  "q2": "SELECT id, salary FROM emp",
  "max_bound": 3
}
EOF
```

### Parsing DDL to JSON schema

```bash
./bin/eql parse-ddl --dialect postgres --ddl schema.sql
```

If `--ddl` is omitted, `parse-ddl` reads DDL from `stdin`.

### Common flags (`check`, `inspect`, `check-batch`, `check-fragment`)

| Flag | Default | Description |
| --- | --- | --- |
| `--dialect` | `postgres` | Target SQL dialect: `postgres` (PG 18) or `mysql` (MySQL 8.0) |
| `--ddl` | `""` | DDL string or path to a `.sql` file |
| `--schema` | `""` | Path to a normalized JSON schema file (alternative to `--ddl`) |
| `--q1` | `""` | First SQL query or path to a `.sql` file |
| `--q2` | `""` | Second SQL query or path to a `.sql` file |
| `--bound` | `3` | Maximum rows per base table (checks `0..N` incrementally) |
| `--auto-bound` | `true` | Raise the bound automatically when `LIMIT`/`OFFSET`, `HAVING`, or window frames exceed `--bound` |
| `--auto-bound-cap` | `6` | Upper limit on the cardinality bound when `--auto-bound` is enabled |
| `--strict-numeric` | `false` | Model exact `NUMERIC(p, s)` scale (including `p > 18`) and `INT2`/`INT4`/`INT8` column value ranges |
| `--check-overflow` | `false` | Detect asymmetric `INT2`/`INT4`/`INT8` arithmetic overflow between `q1` and `q2` |
| `--validate-dsn` | `""` | Live PostgreSQL or MySQL DSN to confirm counterexamples and filter spurious SMT models via CEGAR |
| `--minimize` | `true` | Delta-minimize live-confirmed counterexamples to 1-minimal row sets |
| `--cegar-rounds` | `3` | Maximum spurious CEGAR refinement rounds per bound when `--validate-dsn` is set |
| `--strict-order` | `false` | Treat asymmetric top-level `ORDER BY` as a blocking mismatch |
| `--timeout` | `5s` | Z3 solver timeout per cardinality bound |
| `--format` | `json` | Output format: `json` or `compact` |
| `--stdin` | `false` | Read the verification request as JSON from `stdin` |
| `--z3` | `z3` | Path to the `z3` executable |

### Exit codes

- `0`: `EQUIVALENT`, `EQUIVALENT_BOUNDED`, or `inspect` / `parse-ddl` / `dump-schema` succeeded
- `1`: `NOT_EQUIVALENT` (counterexample found)
- `2`: `INVALID_QUERY`, `UNSUPPORTED`, `UNKNOWN`, or CLI usage error
