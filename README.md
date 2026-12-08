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
