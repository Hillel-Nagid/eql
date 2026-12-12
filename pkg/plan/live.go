package plan

import (
	"context"
	"database/sql"
	"errors"
	"fmt"
	"strings"

	"github.com/go-sql-driver/mysql"
	"github.com/jackc/pgx/v5"
	"github.com/jackc/pgx/v5/pgconn"
	"github.com/jackc/pgx/v5/stdlib"

	"eql/pkg/dialect"
)

// Driver errors can contain the original DSN, SQL or bound values. Report
// server codes for diagnostics without forwarding connection details.
func dbError(ctx context.Context, operation string, err error) error {
	if ctx.Err() != nil {
		return fmt.Errorf("%s: %w", operation, ctx.Err())
	}
	var p *pgconn.PgError
	if errors.As(err, &p) {
		return fmt.Errorf("%s: PostgreSQL SQLSTATE %s", operation, p.Code)
	}
	var m *mysql.MySQLError
	if errors.As(err, &m) {
		return fmt.Errorf("%s: MySQL error %d", operation, m.Number)
	}
	return fmt.Errorf("%s failed; check connection, permissions and parameter types", operation)
}

func open(r Request) (*sql.DB, error) {
	if r.Dialect == dialect.Postgres {
		cfg, err := pgx.ParseConfig(r.DSN)
		if err != nil {
			return nil, fmt.Errorf("invalid PostgreSQL dsn")
		}
		cfg.DefaultQueryExecMode = pgx.QueryExecModeDescribeExec
		return stdlib.OpenDB(*cfg), nil
	}
	cfg, err := mysql.ParseDSN(r.DSN)
	if err != nil {
		return nil, fmt.Errorf("invalid MySQL dsn")
	}
	cfg.MultiStatements, cfg.InterpolateParams = false, false
	connector, err := mysql.NewConnector(cfg)
	if err != nil {
		return nil, fmt.Errorf("invalid MySQL connection options")
	}
	return sql.OpenDB(connector), nil
}

func begin(ctx context.Context, db *sql.DB, r Request) (*sql.Tx, string, error) {
	tx, err := db.BeginTx(ctx, &sql.TxOptions{Isolation: sql.LevelRepeatableRead, ReadOnly: true})
	if err != nil {
		return nil, "", dbError(ctx, "start read-only transaction", err)
	}
	versionSQL := "SHOW server_version"
	settings := []string{
		fmt.Sprintf("SET LOCAL statement_timeout = %d", r.TimeoutMS),
		"SET LOCAL plan_cache_mode = force_custom_plan",
	}
	if r.Dialect == dialect.MySQL {
		versionSQL = "SELECT VERSION()"
		settings = []string{fmt.Sprintf("SET SESSION max_execution_time = %d", r.TimeoutMS)}
	}
	var version string
	if err := tx.QueryRowContext(ctx, versionSQL).Scan(&version); err != nil {
		tx.Rollback()
		return nil, "", dbError(ctx, "get server version", err)
	}
	if (r.Dialect == dialect.Postgres && !strings.HasPrefix(version, "18.")) ||
		(r.Dialect == dialect.MySQL && !strings.HasPrefix(version, "8.0.")) {
		tx.Rollback()
		return nil, "", fmt.Errorf("unsupported server version %q: expected PostgreSQL 18 or MySQL 8.0", version)
	}
	for _, statement := range settings {
		if _, err := tx.ExecContext(ctx, statement); err != nil {
			tx.Rollback()
			return nil, "", dbError(ctx, "set plan safeguards", err)
		}
	}
	return tx, version, nil
}

func explain(ctx context.Context, tx *sql.Tx, r Request, query string, args []any) (Metrics, error) {
	var raw []byte
	if r.Dialect == dialect.Postgres {
		prefix := "EXPLAIN (FORMAT JSON) "
		if r.Analyze {
			prefix = "EXPLAIN (ANALYZE, BUFFERS, TIMING OFF, FORMAT JSON) "
		}
		if err := tx.QueryRowContext(ctx, prefix+query, args...).Scan(&raw); err != nil {
			return Metrics{}, dbError(ctx, "PostgreSQL EXPLAIN", err)
		}
		return postgresPlan(raw, r.Analyze)
	}
	if err := tx.QueryRowContext(ctx, "EXPLAIN FORMAT=JSON "+query, args...).Scan(&raw); err != nil {
		return Metrics{}, dbError(ctx, "MySQL EXPLAIN", err)
	}
	m, err := mysqlPlan(raw)
	if err != nil || !r.Analyze {
		return m, err
	}
	var tree string
	if err := tx.QueryRowContext(ctx, "EXPLAIN ANALYZE "+query, args...).Scan(&tree); err != nil {
		return Metrics{}, dbError(ctx, "MySQL EXPLAIN ANALYZE", err)
	}
	err = m.mysqlAnalyze(tree)
	return m, err
}
