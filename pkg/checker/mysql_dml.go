package checker

import (
	"fmt"
	"strings"

	"github.com/pingcap/tidb/pkg/parser"
	"github.com/pingcap/tidb/pkg/parser/ast"
	"github.com/pingcap/tidb/pkg/parser/mysql"

	"eql/pkg/schema"
)

// Check the original DDL as the normalized schema can omit important
// details such as UNSIGNED, generated columns and ON UPDATE expressions.
func checkMySQLStateDDL(ddl string) error {
	stmts, warnings, err := parser.New().Parse(ddl, "", "")
	if err != nil {
		return err
	}
	if len(warnings) != 0 {
		return warnings[0]
	}
	for _, node := range stmts {
		create, ok := node.(*ast.CreateTableStmt)
		if !ok || create.Table.Schema.O != "" || create.Partition != nil || create.ReferTable != nil || create.Select != nil {
			return fmt.Errorf("expected plain MySQL CREATE TABLE definitions")
		}
		for _, col := range create.Cols {
			if col.Tp == nil || mysql.HasUnsignedFlag(col.Tp.GetFlag()) || mysql.HasZerofillFlag(col.Tp.GetFlag()) {
				return fmt.Errorf("UNSIGNED and ZEROFILL columns are unsupported")
			}
			for _, opt := range col.Options {
				switch opt.Tp {
				case ast.ColumnOptionGenerated, ast.ColumnOptionOnUpdate, ast.ColumnOptionReference, ast.ColumnOptionAutoRandom:
					return fmt.Errorf("generated, ON UPDATE and foreign key columns are unsupported")
				}
			}
		}
		for _, c := range create.Constraints {
			if c.Tp == ast.ConstraintForeignKey {
				return fmt.Errorf("foreign keys are unsupported")
			}
			for _, k := range c.Keys {
				if k.Column == nil {
					return fmt.Errorf("expression indexes are unsupported")
				}
			}
		}
	}
	return nil
}

func parseMySQLDML(sql string) (string, stateRenderer, error) {
	stmt, err := parseMySQLStatement(sql)
	if err != nil {
		return "", nil, err
	}
	var refs *ast.TableRefsClause
	var where ast.ExprNode
	switch n := stmt.(type) {
	case *ast.UpdateStmt:
		refs, where = n.TableRefs, n.Where
	case *ast.DeleteStmt:
		refs, where = n.TableRefs, n.Where
	case *ast.InsertStmt:
		refs = n.Table
	}
	table := mysqlSingleTable(refs)
	if table == nil {
		return "", nil, nil
	}
	return table.Name.O, func(t *schema.Table, s *schema.Schema) (string, error) {
		if !signedIntTable(t) || !mysqlRowExpr(where, nil, nil) {
			return "", fmt.Errorf("MySQL DML requires signed-integer tables and row-local predicates")
		}
		from, err := mysqlSQL(refs.TableRefs.Left)
		if err != nil {
			return "", err
		}
		pred := "TRUE"
		if where != nil {
			pred, err = mysqlSQL(where)
			if err != nil {
				return "", err
			}
		}
		cols := make([]string, len(t.Columns))
		for i, c := range t.Columns {
			cols[i] = quoteMySQL(c.Name)
		}
		var suffix string
		switch n := stmt.(type) {
		case *ast.UpdateStmt:
			// MySQL may evaluate SET assignments left-to-right. Do not
			// reuse the simultaneous PostgreSQL projection for multiple SETs.
			if len(n.List) != 1 || n.With != nil || n.Order != nil || n.Limit != nil || n.IgnoreErr ||
				n.MultipleTable || n.Priority != mysql.NoPriority || len(n.Returning)+len(n.TableHints) != 0 {
				return "", fmt.Errorf("MySQL UPDATE supports one assignment without modifiers, ORDER BY or LIMIT")
			}
			a := n.List[0]
			c, i, ok := t.ColumnByName(a.Column.Name.O)
			if !ok || a.Column.Schema.O != "" || a.Column.Table.O != "" || !mysqlRowExpr(a.Expr, t, c) {
				return "", fmt.Errorf("unsupported MySQL assignment to %q", a.Column.Name.O)
			}
			if err := checkWrittenColumn(s, t, c.Name); err != nil {
				return "", err
			}
			value, err := mysqlSQL(a.Expr)
			if err != nil {
				return "", err
			}
			cols[i] = "CASE WHEN " + pred + " THEN " + value + " ELSE " + cols[i] + " END AS " + cols[i]
		case *ast.DeleteStmt:
			if n.With != nil || n.Order != nil || n.Limit != nil || n.IgnoreErr || n.Quick || n.IsMultiTable ||
				n.Priority != mysql.NoPriority || len(n.Returning)+len(n.TableHints) != 0 {
				return "", fmt.Errorf("MySQL DELETE requires one table without modifiers, ORDER BY or LIMIT")
			}
			suffix = " WHERE (" + pred + ") IS NOT TRUE"
		case *ast.InsertStmt:
			suffix, err = mysqlInsertRows(n, t, s)
			if err != nil {
				return "", err
			}
		}
		return "SELECT " + strings.Join(cols, ", ") + " FROM " + from + suffix, nil
	}, nil
}

func mysqlInsertRows(ins *ast.InsertStmt, t *schema.Table, s *schema.Schema) (string, error) {
	if ins.IsReplace || ins.IgnoreErr || ins.Setlist || ins.Priority != mysql.NoPriority || ins.RowAlias.O != "" ||
		len(ins.PartitionNames)+len(ins.OnDuplicate)+len(ins.Returning)+len(ins.TableHints)+len(ins.ColumnAliases) != 0 {
		return "", fmt.Errorf("expected plain MySQL INSERT without IGNORE, REPLACE, ON DUPLICATE KEY or modifiers")
	}
	n := len(t.Columns)
	if len(ins.Columns) != 0 && len(ins.Columns) != n {
		return "", fmt.Errorf("INSERT must supply every target column")
	}
	order := make([]int, n)
	seen := make(map[int]bool)
	for i := range n {
		pos := i
		if len(ins.Columns) != 0 {
			col := ins.Columns[i]
			_, idx, ok := t.ColumnByName(col.Name.O)
			if !ok || seen[idx] || col.Schema.O != "" || col.Table.O != "" {
				return "", fmt.Errorf("unsupported or duplicate INSERT column %q", col.Name.O)
			}
			pos = idx
		}
		if err := checkWrittenColumn(s, t, t.Columns[pos].Name); err != nil {
			return "", err
		}
		order[i], seen[pos] = pos, true
	}
	if ins.Select != nil {
		sel, _ := ins.Select.(*ast.SelectStmt)
		if !simpleMySQLSelect(sel) || len(sel.Fields.Fields) != n {
			return "", fmt.Errorf("expected one explicit row-local MySQL INSERT ... SELECT")
		}
		var source *schema.Table
		if sel.From != nil {
			if table := mysqlSingleTable(sel.From); table != nil {
				source, _ = s.TableByName(table.Name.O)
			}
			if !signedIntTable(source) {
				return "", fmt.Errorf("expected one signed-integer INSERT source")
			}
		}
		fields := make([]*ast.SelectField, n)
		for i, pos := range order {
			f := sel.Fields.Fields[i]
			if !mysqlRowExpr(f.Expr, source, &t.Columns[pos]) {
				return "", fmt.Errorf("unsupported INSERT projection for %q", t.Columns[pos].Name)
			}
			fields[pos] = f
		}
		sel.Fields.Fields = fields
		query, err := mysqlSQL(sel)
		return " UNION ALL " + query, err
	}
	if len(ins.Lists) == 0 || len(ins.Lists) > maxUnrolledRows {
		return "", fmt.Errorf("expected 1..%d explicit INSERT rows", maxUnrolledRows)
	}
	var suffix strings.Builder
	for _, row := range ins.Lists {
		if len(row) != n {
			return "", fmt.Errorf("INSERT requires %d values per row", n)
		}
		values := make([]string, n)
		for i, pos := range order {
			if !mysqlRowExpr(row[i], nil, &t.Columns[pos]) {
				return "", fmt.Errorf("unsupported INSERT value for %q", t.Columns[pos].Name)
			}
			value, err := mysqlSQL(row[i])
			if err != nil {
				return "", err
			}
			values[pos] = value
		}
		suffix.WriteString(" UNION ALL SELECT " + strings.Join(values, ", "))
	}
	return suffix.String(), nil
}
