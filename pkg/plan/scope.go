package plan

import (
	"context"
	"database/sql"
	"fmt"

	pg "github.com/pganalyze/pg_query_go/v18"
	"github.com/pingcap/tidb/pkg/parser"
	"github.com/pingcap/tidb/pkg/parser/ast"

	"eql/pkg/dialect"
)

// The equivalence frontend resolves tables and known functions by their last
// name component. Live plans must also check the namespace, or a qualified
// name could resolve to a different object than the one validated.
func checkScope(d dialect.Dialect, query, schema string) error {
	if d == dialect.Postgres {
		summary, err := pg.Summary(query, pg.ParseDefault, -1)
		if err != nil {
			return fmt.Errorf("could not inspect PostgreSQL query scope")
		}
		for _, t := range summary.Tables {
			if t.SchemaName != "" && t.SchemaName != schema {
				return fmt.Errorf("table outside the active schema")
			}
		}
		for _, f := range summary.Functions {
			if f.SchemaName != "" && f.SchemaName != "pg_catalog" {
				return fmt.Errorf("custom function namespaces are not supported")
			}
		}
		return nil
	}
	stmts, _, err := parser.New().Parse(query, "", "")
	if err != nil || len(stmts) != 1 {
		return fmt.Errorf("expected a single MySQL query")
	}
	v := mysqlScope{schema: schema}
	stmts[0].Accept(&v)
	return v.err
}

type mysqlScope struct {
	schema string
	err    error
}

func (v *mysqlScope) Enter(n ast.Node) (ast.Node, bool) {
	switch node := n.(type) {
	case *ast.TableName:
		if node.Schema.O != "" && node.Schema.O != v.schema {
			v.err = fmt.Errorf("table outside the active database")
		}
	case *ast.FuncCallExpr:
		if node.Schema.O != "" {
			v.err = fmt.Errorf("stored functions are not supported")
		}
	}
	return n, v.err != nil
}

func (v *mysqlScope) Leave(n ast.Node) (ast.Node, bool) { return n, v.err == nil }

func checkSnapshot(ctx context.Context, tx *sql.Tx, d dialect.Dialect, schema string, tables map[string]bool) error {
	if d == dialect.Postgres {
		// Restrict unqualified resolution to builtins and the schema inspected.
		_, err := tx.ExecContext(ctx, `SELECT pg_catalog.set_config('search_path', 'pg_catalog,' || pg_catalog.quote_ident($1), true)`, schema)
		if err != nil {
			return dbError(ctx, "set PostgreSQL search path", err)
		}
		return nil
	}
	// REPEATABLE READ does not provide snapshot isolation on MyISAM.
	for table := range tables {
		var matches int
		err := tx.QueryRowContext(ctx, `SELECT COUNT(*) FROM information_schema.tables
			WHERE table_schema = DATABASE() AND LOWER(table_name) = ? AND engine = 'InnoDB'`, table).Scan(&matches)
		if err != nil {
			return dbError(ctx, "check MySQL storage engine", err)
		}
		if matches != 1 {
			return fmt.Errorf("matching snapshots require InnoDB base tables: %s", table)
		}
	}
	return nil
}
