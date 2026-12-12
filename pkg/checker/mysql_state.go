package checker

import (
	"fmt"
	"strings"

	"github.com/pingcap/tidb/pkg/parser"
	"github.com/pingcap/tidb/pkg/parser/ast"
	"github.com/pingcap/tidb/pkg/parser/format"
	"github.com/pingcap/tidb/pkg/parser/opcode"
	"github.com/pingcap/tidb/pkg/parser/test_driver"

	"eql/pkg/schema"
)

func parseMySQLStatement(sql string) (ast.StmtNode, error) {
	if strings.ContainsRune(sql, 0) || strings.Contains(sql, "/*!") {
		return nil, fmt.Errorf("NUL and version-dependent executable comments are not supported")
	}
	stmts, warnings, err := parser.New().Parse(sql, "", "")
	if err != nil {
		return nil, err
	}
	if len(warnings) > 0 {
		return nil, warnings[0]
	}
	if len(stmts) != 1 {
		return nil, fmt.Errorf("expected one MySQL statement, got %d", len(stmts))
	}
	return stmts[0], nil
}

func mysqlSQL(node ast.Node) (string, error) {
	var b strings.Builder
	flags := format.DefaultRestoreFlags | format.RestoreBracketAroundBinaryOperation | format.RestoreSpacesAroundBinaryOperation
	if err := node.Restore(format.NewRestoreCtx(flags, &b)); err != nil {
		return "", err
	}
	return b.String(), nil
}

func quoteMySQL(name string) string {
	return "`" + strings.ReplaceAll(name, "`", "``") + "`"
}

func mysqlSource(node ast.ResultSetNode) (*ast.TableSource, *ast.TableName) {
	src, ok := node.(*ast.TableSource)
	if !ok || src.Lateral || len(src.ColumnNames) != 0 {
		return nil, nil
	}
	t, ok := src.Source.(*ast.TableName)
	if !ok || t.Schema.O != "" || len(t.PartitionNames) > 0 || len(t.IndexHints) > 0 ||
		t.AsOf != nil || t.TableSample != nil || strings.HasPrefix(t.Name.L, levelPrefix) {
		return nil, nil
	}
	return src, t
}

func mysqlSingleTable(refs *ast.TableRefsClause) *ast.TableName {
	if refs == nil || refs.TableRefs == nil || refs.TableRefs.Right != nil {
		return nil
	}
	_, t := mysqlSource(refs.TableRefs.Left)
	return t
}

// Exclude implicit string/number conversions, unsigned arithmetic, and
// assignment or recursive-column truncation for non-integer data.
func signedIntTable(t *schema.Table) bool {
	if t == nil || len(t.Columns) == 0 {
		return false
	}
	for _, c := range t.Columns {
		if c.Type != schema.TypeInt || strings.Contains(strings.ToUpper(c.RawType), "UNSIGNED") {
			return false
		}
	}
	return true
}

// When dst is non-nil the expression is a write. Check nullable source
// columns before allowing any assignment to a NOT NULL destination.
func mysqlRowExpr(expr ast.ExprNode, source *schema.Table, dst *schema.Column) bool {
	switch n := expr.(type) {
	case nil:
		return dst == nil
	case *test_driver.ValueExpr:
		return n.Datum.Kind() == test_driver.KindInt64 || (n.Datum.Kind() == test_driver.KindNull && (dst == nil || dst.Nullable))
	case *ast.ColumnNameExpr:
		if n.Name.Schema.O != "" {
			return false
		}
		if dst == nil {
			return true
		}
		if source == nil {
			return false
		}
		c, _, ok := source.ColumnByName(n.Name.Name.O)
		return ok && (dst.Nullable || !c.Nullable) && c.BitWidth == dst.BitWidth
	case *ast.ParenthesesExpr:
		return mysqlRowExpr(n.Expr, source, dst)
	case *ast.UnaryOperationExpr:
		switch n.Op {
		case opcode.Plus, opcode.Minus, opcode.Not, opcode.Not2:
			return mysqlRowExpr(n.V, source, dst)
		}
	case *ast.BinaryOperationExpr:
		switch n.Op {
		case opcode.Plus, opcode.Minus, opcode.Mul, opcode.GE, opcode.GT, opcode.LE, opcode.LT,
			opcode.EQ, opcode.NE, opcode.NullEQ, opcode.LogicAnd, opcode.LogicOr:
			return mysqlRowExpr(n.L, source, dst) && mysqlRowExpr(n.R, source, dst)
		}
	case *ast.IsNullExpr:
		return mysqlRowExpr(n.Expr, source, dst)
	case *ast.IsTruthExpr:
		return mysqlRowExpr(n.Expr, source, dst)
	case *ast.CaseExpr:
		for _, arm := range n.WhenClauses {
			if !mysqlRowExpr(arm.Expr, nil, nil) || !mysqlRowExpr(arm.Result, source, dst) {
				return false
			}
		}
		return mysqlRowExpr(n.Value, nil, nil) && mysqlRowExpr(n.ElseClause, source, dst)
	}
	return false
}

func simpleMySQLSelect(s *ast.SelectStmt) bool {
	return s != nil && s.Kind == ast.SelectStmtKindSelect && s.Fields != nil && !s.Distinct &&
		s.With == nil && s.OrderBy == nil && s.Limit == nil && s.GroupBy == nil && s.Having == nil &&
		len(s.WindowSpecs) == 0 && s.SelectIntoOpt == nil && s.LockInfo == nil && len(s.TableHints) == 0 &&
		!s.CalcFoundRows && mysqlRowExpr(s.Where, nil, nil)
}

func unrollMySQL(stmt ast.StmtNode, req Request, depth, bound int) (string, error) {
	outer, ok := stmt.(*ast.SelectStmt)
	if !ok || outer.With == nil || !outer.With.IsRecursive {
		if set, ok := stmt.(*ast.SetOprStmt); ok && set.With != nil && set.With.IsRecursive {
			return "", fmt.Errorf("expected a simple SELECT over the recursive CTE")
		}
		return "", nil
	}
	if len(outer.With.CTEs) != 1 {
		return "", fmt.Errorf("expected exactly one recursive CTE")
	}
	cte := outer.With.CTEs[0]
	outer.With = nil
	body, ok := cte.Query.Query.(*ast.SetOprStmt)
	if !ok || body.With != nil || body.OrderBy != nil || body.Limit != nil || body.SelectList == nil ||
		body.SelectList.With != nil || body.SelectList.OrderBy != nil || body.SelectList.Limit != nil || len(body.SelectList.Selects) != 2 {
		return "", fmt.Errorf("expected MySQL SELECT seed UNION ALL SELECT step without nested WITH, ORDER BY or LIMIT")
	}
	seed, _ := body.SelectList.Selects[0].(*ast.SelectStmt)
	step, _ := body.SelectList.Selects[1].(*ast.SelectStmt)
	if !simpleMySQLSelect(seed) || !simpleMySQLSelect(step) || !simpleMySQLSelect(outer) ||
		step.AfterSetOperator == nil || *step.AfterSetOperator != ast.UnionAll || step.From == nil {
		return "", fmt.Errorf("expected simple row-local MySQL SELECTs with UNION ALL")
	}
	for _, sel := range []*ast.SelectStmt{seed, step, outer} {
		for _, field := range sel.Fields.Fields {
			if !mysqlRowExpr(field.Expr, nil, nil) || (field.WildCard != nil && sel != outer) {
				return "", fmt.Errorf("recursive terms must have explicit integer projections without functions or subqueries")
			}
		}
	}
	if out := mysqlSingleTable(outer.From); out == nil || out.Name.L != cte.Name.L {
		return "", fmt.Errorf("expected the recursive CTE as the only output source")
	}
	var cols []string
	for _, col := range cte.ColNameList {
		cols = append(cols, quoteMySQL(col.O))
	}
	if len(cols) == 0 {
		for _, f := range seed.Fields.Fields {
			name := f.AsName.O
			if ref, ok := f.Expr.(*ast.ColumnNameExpr); ok && name == "" {
				name = ref.Name.Name.O
			}
			if name == "" {
				return "", fmt.Errorf("provide recursive CTE column names or named seed projections")
			}
			cols = append(cols, quoteMySQL(name))
		}
	}
	s := req.Schema
	if s == nil {
		var err error
		s, _, err = schema.ParseDDL(req.Dialect, req.DDL)
		if err != nil {
			return "", err
		}
	}
	isBase := func(name *ast.TableName) bool {
		if name == nil || name.Name.L == cte.Name.L {
			return false
		}
		t, _ := s.TableByName(name.Name.O)
		return signedIntTable(t)
	}
	width, factor := 1, 1
	if seed.From != nil {
		if !isBase(mysqlSingleTable(seed.From)) {
			return "", fmt.Errorf("MySQL seed supports one nonrecursive signed-integer table")
		}
		width = bound
	}
	join := step.From.TableRefs
	src, ref := mysqlSource(join.Left)
	if join.Right != nil {
		right, base := mysqlSource(join.Right)
		if base != nil && base.Name.L == cte.Name.L {
			src, ref, base = right, base, ref
		}
		if !isBase(base) || join.Tp != ast.CrossJoin || join.On == nil || join.StraightJoin ||
			!mysqlRowExpr(join.On.Expr, nil, nil) {
			return "", fmt.Errorf("only one INNER JOIN ... ON to a signed-integer table is supported in a MySQL step")
		}
		factor = bound
	}
	if ref == nil || ref.Name.L != cte.Name.L {
		return "", fmt.Errorf("step must read the recursive CTE exactly once")
	}
	if src.AsName.O == "" {
		src.AsName = ref.Name
	}
	main, err := mysqlSQL(outer)
	if err != nil {
		return "", err
	}
	return recursiveLevels(depth, width, factor, quoteMySQL(cte.Name.O), "("+strings.Join(cols, ", ")+")", main,
		func(previous string) (string, error) {
			if previous == "" {
				return mysqlSQL(seed)
			}
			ref.Name = ast.NewCIStr(previous)
			return mysqlSQL(step)
		})
}
