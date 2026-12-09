# eql

`eql` is a bounded SQL query equivalence verifier written in Go for PostgreSQL 18 and MySQL 8.0, implementing the VeriEQL (*OOPSLA '24*) verification approach. Given a database schema and two SQL queries, it parses both queries with native dialect parsers (`pg_query_go` for PostgreSQL and the TiDB parser for MySQL), runs static schema and semantic validation, lowers them to a canonical intermediate representation, and encodes bounded equivalence checks as SMT-LIB2 constraints solved by Z3. Within a configurable per-table row bound, it checks equivalence under bag or list semantics, supporting correlated subqueries, `LATERAL` joins, bounded window functions, `FILTER` aggregates, exact `NUMERIC(p, s)` scaling, and integer overflow detection. When two queries are not equivalent, `eql` produces a concrete counterexample database, which can optionally be validated and delta-minimized against a live PostgreSQL or MySQL instance via CEGAR refinement.

## Requirements

- **Go 1.27+** with **CGO enabled** and a C compiler (required by `pg_query_go/v18` for `libpg_query`)
- **Z3** (`z3` binary on `PATH`, or specified via `--z3`)
- **PostgreSQL 18** or **MySQL 8.0** *(optional)*: only required when using live counterexample validation (`--validate-dsn`)

## Build

Build the CLI binary:

```bash
go build -o bin/eql ./cmd/eql
```

Run the test suite:

```bash
go test ./...
```

## Usage

`eql` provides three subcommands:

- `eql check [flags]`: run static analysis and incremental bounded SMT equivalence verification.
- `eql inspect [flags]`: run static syntax, schema, and supported-subset checks without invoking Z3.
- `eql parse-ddl [flags]`: parse PostgreSQL or MySQL `CREATE TABLE` DDL into a normalized JSON schema.

Arguments to `--ddl`, `--q1`, and `--q2` accept either an inline SQL string or a path to a `.sql` file.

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

### Static inspection (without Z3)

```bash
./bin/eql inspect \
  --dialect postgres \
  --ddl schema.sql \
  --q1 q1.sql \
  --q2 q2.sql \
  --format json
```

### Reading JSON requests from stdin

For scripting or programmatic integration, `check` and `inspect` can read a JSON request payload from `stdin`:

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

### Flags (`check` and `inspect`)

| Flag | Default | Description |
| --- | --- | --- |
| `--dialect` | `postgres` | Target SQL dialect: `postgres` (PG 18) or `mysql` (MySQL 8.0) |
| `--ddl` | `""` | `CREATE TABLE` DDL string or path to a `.sql` file |
| `--schema` | `""` | Path to a normalized JSON schema file (alternative to `--ddl`) |
| `--q1` | `""` | First SQL query or path to a `.sql` file |
| `--q2` | `""` | Second SQL query or path to a `.sql` file |
| `--bound` | `3` | Maximum rows per base table (checks `0..N` incrementally) |
| `--auto-bound` | `true` | Raise the bound automatically when `LIMIT`/`OFFSET`, `HAVING`, or window frames exceed `--bound` |
| `--auto-bound-cap` | `6` | Upper limit on the cardinality bound when `--auto-bound` is enabled |
| `--strict-numeric` | `false` | Model exact `NUMERIC(p, s)` scale and `INT2`/`INT4`/`INT8` column value ranges |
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

- `0`: `EQUIVALENT`, `EQUIVALENT_BOUNDED`, or `inspect` passed with no blocking issues
- `1`: `NOT_EQUIVALENT` (counterexample found)
- `2`: `INVALID_QUERY`, `UNSUPPORTED`, `UNKNOWN`, or CLI usage error
