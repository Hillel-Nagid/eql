package validator

import (
	"context"
	"database/sql"
	"database/sql/driver"
	"errors"
	"fmt"
	"strings"
	"time"

	"github.com/go-sql-driver/mysql"
	"github.com/jackc/pgx/v5/pgconn"
	_ "github.com/jackc/pgx/v5/stdlib"
	pg "github.com/pganalyze/pg_query_go/v18"
	"github.com/pingcap/tidb/pkg/parser"
	"github.com/pingcap/tidb/pkg/parser/ast"

	"eql/pkg/dialect"
	"eql/pkg/schema"
	"eql/pkg/smt"
)

func Open(d dialect.Dialect, dsn string) (*sql.DB, error) {
	if dsn == "" || !d.Valid() {
		return nil, fmt.Errorf("a valid dialect and DSN are required")
	}
	if d == dialect.Postgres {
		return sql.Open("pgx", dsn)
	}
	config, err := mysql.ParseDSN(dsn)
	if err != nil {
		return nil, fmt.Errorf("invalid mysql DSN")
	}
	// Retain raw date/time values (including zero dates), server-side
	// parameters and the one-statement guarantee, regardless of DSN defaults.
	config.ParseTime = false
	config.MultiStatements = false
	config.InterpolateParams = false
	connector, err := mysql.NewConnector(config)
	if err != nil {
		return nil, err
	}
	return sql.OpenDB(connector), nil
}

func (v *SQLValidator) ValidateCandidate(ctx context.Context, d dialect.Dialect, ddl string, s *schema.Schema, q1, q2 string, ce *smt.Counterexample, list bool) (Outcome, error) {
	db, err := Open(d, v.DSN)
	if err != nil {
		return Outcome{Inconclusive: true}, err
	}
	defer db.Close()
	return validate(ctx, db, d, ddl, s, q1, q2, ce, list)
}

// ValidateOnDB is the table-only compatibility entry point.
func ValidateOnDB(ctx context.Context, db *sql.DB, d dialect.Dialect, ddl string, s *schema.Schema, q1, q2 string, tables []smt.CounterexampleTable, list bool) (Outcome, error) {
	return validate(ctx, db, d, ddl, s, q1, q2, &smt.Counterexample{Tables: tables}, list)
}

func validate(ctx context.Context, db *sql.DB, d dialect.Dialect, ddl string, s *schema.Schema, q1, q2 string, ce *smt.Counterexample, list bool) (Outcome, error) {
	if ce == nil {
		return Outcome{Inconclusive: true}, fmt.Errorf("missing counterexample")
	}
	pair, err := BindPairMapped(d, q1, q2, ce.Params, ce.Bindings, true)
	if err != nil {
		return Outcome{Inconclusive: true}, err
	}
	var sets [2]ResultSet
	err = WithFixture(ctx, db, d, ddl, s, ce.Tables, func(tx *sql.Tx) error {
		var err error
		sets, err = QueryPair(ctx, tx, pair, 100000, 32<<20)
		return err
	})
	if errors.Is(err, errRejected) {
		return Outcome{DiffReason: err.Error()}, nil
	}
	if err != nil {
		return Outcome{Inconclusive: true}, err
	}
	return outcome(sets, list), nil
}

// Only violations of definite integrity constraints disprove an input.
// FK failures can also mean an insertion-order problem (cycles/self-FKs).
var errRejected = errors.New("counterexample violates a database constraint")

func insertFailure(err error) error {
	var p *pgconn.PgError
	var m *mysql.MySQLError
	if errors.As(err, &p) && (p.Code == "23502" || p.Code == "23505" || p.Code == "23514") ||
		errors.As(err, &m) && (m.Number == 1048 || m.Number == 1062 || m.Number == 3819) {
		return fmt.Errorf("%w: %v", errRejected, err)
	}
	return err
}

// fixtureDDL checks the entire input before executing any statement. Restrict
// migrations to local table definitions. In particular, a USE, COMMIT, SET,
// qualified relation or CREATE ... AS SELECT must not escape isolation.
func fixtureDDL(d dialect.Dialect, ddl string) ([]string, error) {
	if strings.IndexByte(ddl, 0) >= 0 {
		return nil, fmt.Errorf("NUL in DDL")
	}
	if d == dialect.Postgres {
		tree, err := pg.Parse(ddl, pg.ParseDefault)
		if err != nil {
			return nil, err
		}
		for _, st := range tree.Stmts {
			c := st.Stmt.GetCreateStmt()
			if c == nil || c.Relation.Relpersistence != "p" || c.Relation.Schemaname != "" || len(c.InhRelations) != 0 || c.Partspec != nil || c.Tablespacename != "" || c.AccessMethod != "" {
				return nil, fmt.Errorf("only local CREATE TABLE definitions are allowed")
			}
		}
		tokens, err := pg.Scan(ddl)
		if err != nil {
			return nil, err
		}
		for _, t := range tokens.Tokens {
			switch strings.ToLower(ddl[t.Start:t.End]) {
			case ".", "like", "nextval", "setval", "set_config", "tablespace", "inherits":
				return nil, fmt.Errorf("unsupported external reference in fixture DDL")
			}
		}
		return []string{ddl}, nil
	}
	if strings.Contains(ddl, "/*!") || strings.Contains(strings.ToUpper(ddl), "/*M!") || strings.Contains(ddl, `\`) {
		return nil, fmt.Errorf("executable comments or ambiguous escapes in MySQL DDL")
	}
	trees, warnings, err := parser.New().Parse(ddl, "", "")
	if err != nil || len(warnings) != 0 {
		return nil, fmt.Errorf("cannot safely parse MySQL fixture DDL: %v %v", err, warnings)
	}
	var stmts []string
	for _, st := range trees {
		c, ok := st.(*ast.CreateTableStmt)
		if !ok || c.TemporaryKeyword != ast.TemporaryNone || c.ReferTable != nil || c.Select != nil || c.Partition != nil {
			return nil, fmt.Errorf("only local CREATE TABLE definitions are allowed")
		}
		for _, opt := range c.Options {
			switch opt.Tp {
			case ast.TableOptionCharset, ast.TableOptionCollate, ast.TableOptionComment, ast.TableOptionAutoIncrement:
			case ast.TableOptionEngine:
				if !strings.EqualFold(opt.StrValue, "innodb") {
					return nil, fmt.Errorf("fixture requires InnoDB")
				}
			default:
				return nil, fmt.Errorf("unsupported fixture table option")
			}
		}
		v := mysqlVisitor{isolated: true}
		st.Accept(&v)
		if v.err != nil {
			return nil, v.err
		}
		stmts = append(stmts, st.Text())
	}
	return stmts, nil
}

// WithFixture executes fn against a read-only view of an isolated fixture.
// No untrusted migration commands are run on the user's default schema.
func WithFixture(ctx context.Context, db *sql.DB, d dialect.Dialect, ddl string, s *schema.Schema, tables []smt.CounterexampleTable, fn func(*sql.Tx) error) (retErr error) {
	if db == nil || !d.Valid() {
		return fmt.Errorf("database and dialect required")
	}
	if strings.TrimSpace(ddl) == "" && s != nil {
		for _, con := range s.Constraints {
			if con.Kind != schema.ConstraintNotNull && con.Kind != schema.ConstraintPrimaryKey && con.Kind != schema.ConstraintUnique && con.Kind != schema.ConstraintForeignKey {
				return fmt.Errorf("raw DDL required for constraint %s", con.Kind)
			}
		}
		ddl = SynthesizeDDL(d, s)
	}
	stmts, err := fixtureDDL(d, ddl)
	if err != nil {
		return err
	}
	if s == nil && len(tables) > 0 {
		s, _, err = schema.ParseDDL(d, ddl)
		if err != nil {
			return err
		}
	}
	if err := checkTables(s, tables); err != nil {
		return err
	}
	name := "eql_tmp_" + randHex(12)
	if d == dialect.Postgres {
		tx, err := db.BeginTx(ctx, &sql.TxOptions{Isolation: sql.LevelRepeatableRead})
		if err != nil {
			return err
		}
		defer tx.Rollback()
		for _, stmt := range []string{"CREATE SCHEMA " + name, "SET LOCAL search_path TO " + name + ", pg_catalog, pg_temp", "SET LOCAL standard_conforming_strings = on", "SET LOCAL TIME ZONE 'UTC'", ddl} {
			if strings.TrimSpace(stmt) != "" {
				if _, err := tx.ExecContext(ctx, stmt); err != nil {
					return fmt.Errorf("create postgres fixture: %w", err)
				}
			}
		}
		if err := populate(ctx, tx, d, s, tables); err != nil {
			return err
		}
		if _, err := tx.ExecContext(ctx, "SET CONSTRAINTS ALL IMMEDIATE"); err != nil {
			return insertFailure(err)
		}
		if _, err := tx.ExecContext(ctx, "SET TRANSACTION READ ONLY"); err != nil {
			return err
		}
		return fn(tx)
	}
	conn, err := db.Conn(ctx)
	if err != nil {
		return err
	}
	defer conn.Close()
	// USE and session settings must never leak to the caller's connection pool.
	defer conn.Raw(func(any) error { return driver.ErrBadConn })
	if _, err := conn.ExecContext(ctx, "CREATE DATABASE "+name); err != nil {
		return fmt.Errorf("create mysql fixture: %w", err)
	}
	defer func() {
		cleanup, cancel := context.WithTimeout(context.Background(), 5*time.Second)
		defer cancel()
		stmt := "DROP DATABASE IF EXISTS " + name
		if _, err := conn.ExecContext(cleanup, stmt); err != nil {
			// Cancellation can invalidate a MySQL connection. Release the
			// pool slot before trying cleanup on a fresh connection.
			conn.Close()
			if _, err := db.ExecContext(cleanup, stmt); err != nil {
				retErr = fmt.Errorf("cleanup mysql fixture %s: %w", name, err)
			}
		}
	}()
	for _, stmt := range append([]string{"USE " + name, "SET time_zone = '+00:00'", "SET SESSION default_storage_engine = InnoDB"}, stmts...) {
		if _, err := conn.ExecContext(ctx, stmt); err != nil {
			return fmt.Errorf("create mysql fixture: %w", err)
		}
	}
	if err := populate(ctx, conn, d, s, tables); err != nil {
		return err
	}
	tx, err := conn.BeginTx(ctx, &sql.TxOptions{Isolation: sql.LevelRepeatableRead, ReadOnly: true})
	if err != nil {
		return err
	}
	defer tx.Rollback()
	return fn(tx)
}
