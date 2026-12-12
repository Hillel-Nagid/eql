package frontend

import (
	"fmt"

	"github.com/pganalyze/pg_query_go/v18"
	"github.com/pingcap/tidb/pkg/parser/ast"
	"github.com/pingcap/tidb/pkg/parser/opcode"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

type comparisonLowerer interface {
	addBlocking(DiagnosticCode, Category, string, string, string)
	checkStringEq(ir.Expr, ir.Expr)
}

func extremaType(args []ir.Expr) schema.DataType {
	t := schema.TypeUnknown
	for _, arg := range args {
		next, ok := commonColumnType(t, arg.ExprType())
		if !ok {
			return schema.TypeUnknown
		}
		t = next
	}
	switch t {
	case schema.TypeDate, schema.TypeTimestamp, schema.TypeInt, schema.TypeFloat:
		return t
	}
	return schema.TypeUnknown
}

func comparableTypes(a, b schema.DataType, mysql bool) bool {
	if mysql && (a == schema.TypeBool && b == schema.TypeInt || b == schema.TypeBool && a == schema.TypeInt) {
		return true
	}
	_, compatible := commonColumnType(a, b)
	return compatible
}

func mysqlComparison(op opcode.Op) ir.BinaryOp {
	switch op {
	case opcode.EQ:
		return ir.BinEq
	case opcode.NE:
		return ir.BinNeq
	case opcode.NullEQ:
		return ir.BinNullSafeEq
	case opcode.LT:
		return ir.BinLt
	case opcode.LE:
		return ir.BinLte
	case opcode.GT:
		return ir.BinGt
	case opcode.GE:
		return ir.BinGte
	}
	return ""
}

func pgComparison(name string) ir.BinaryOp {
	switch name {
	case "!=":
		return ir.BinNeq
	case "=", "<>", "<", "<=", ">", ">=":
		return ir.BinaryOp(name)
	}
	return ""
}

func unwrapMySQL(e ast.ExprNode) ast.ExprNode {
	for {
		p, ok := e.(*ast.ParenthesesExpr)
		if !ok {
			return e
		}
		e = p.Expr
	}
}

func (l *mysqlLowerer) operands(e ast.ExprNode, sc *Scope, allowAgg bool) []ir.Expr {
	nodes := []ast.ExprNode{e}
	if row, ok := unwrapMySQL(e).(*ast.RowExpr); ok {
		nodes = row.Values
	}
	return lowerOperands(nodes, sc, allowAgg, l.lowerExpr)
}

func (l *pgLowerer) operands(e *pg_query.Node, sc *Scope, allowAgg bool) []ir.Expr {
	nodes := []*pg_query.Node{e}
	if row := e.GetRowExpr(); row != nil {
		nodes = row.GetArgs()
		if len(nodes) == 0 {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "ROW", "empty row comparisons are unsupported", "")
			return nil
		}
	}
	return lowerOperands(nodes, sc, allowAgg, l.lowerExpr)
}

func lowerOperands[T any](nodes []T, sc *Scope, allowAgg bool, lower func(T, *Scope, bool) ir.Expr) []ir.Expr {
	args := make([]ir.Expr, len(nodes))
	for i, n := range nodes {
		args[i] = lower(n, sc, allowAgg)
		if args[i] == nil {
			return nil
		}
	}
	return args
}

func boolBinary(op ir.BinaryOp, a, b ir.Expr) ir.Expr {
	return &ir.BinaryExpr{Op: op, Left: a, Right: b, Type: schema.TypeBool}
}

func compareRows(l comparisonLowerer, op ir.BinaryOp, lhs, rhs []ir.Expr) ir.Expr {
	if len(lhs) == 0 || len(rhs) == 0 {
		return nil
	}
	if len(lhs) != len(rhs) {
		l.addBlocking(CodeColumnCountMismatch, CategorySchema, "ROW",
			fmt.Sprintf("row comparison has %d columns on the left but %d on the right", len(lhs), len(rhs)), "")
		return nil
	}
	for i := range lhs {
		if _, mysql := l.(*mysqlLowerer); !comparableTypes(lhs[i].ExprType(), rhs[i].ExprType(), mysql) {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "COMPARISON",
				fmt.Sprintf("implicit comparison between %s and %s is not modeled", lhs[i].ExprType(), rhs[i].ExprType()), "cast both operands to a common type")
			return nil
		}
		l.checkStringEq(lhs[i], rhs[i])
	}
	return ir.CompareRows(op, lhs, rhs, boolBinary)
}

func rowInList[T any](l comparisonLowerer, lhs []ir.Expr, list []T, not bool, sc *Scope, allowAgg bool, lower func(T, *Scope, bool) []ir.Expr) ir.Expr {
	var pred ir.Expr
	for _, item := range list {
		cmp := compareRows(l, ir.BinEq, lhs, lower(item, sc, allowAgg))
		if cmp == nil {
			return nil
		}
		if pred == nil {
			pred = cmp
		} else {
			pred = boolBinary(ir.BinOr, pred, cmp)
		}
	}
	if not {
		return &ir.UnaryExpr{Op: ir.UnaryNot, Arg: pred, Type: schema.TypeBool}
	}
	return pred
}

func compareSubquery(l comparisonLowerer, n *ir.InSubqueryExpr) ir.Expr {
	if n.Subquery == nil || len(n.Exprs) == 0 {
		return nil
	}
	if n.Op == "" {
		l.addBlocking(CodeQuantifiedSubquery, CategoryUnsupported, "SUBQUERY", "unsupported subquery comparison operator", "")
		return nil
	}
	attrs := n.Subquery.OutputAttrs()
	if len(attrs) != len(n.Exprs) {
		l.addBlocking(CodeSubqueryMultiColumn, CategorySchema, "SUBQUERY",
			fmt.Sprintf("subquery returns %d columns, expected %d", len(attrs), len(n.Exprs)), "")
		return nil
	}
	if n.Single && !atMostOneRow(n.Subquery) {
		l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "ROW SUBQUERY",
			"cannot guarantee that row subquery returns at most one row", "use a single-row SELECT, aggregate, or LIMIT 1")
		return nil
	}
	for i, a := range attrs {
		l.checkStringEq(n.Exprs[i], &ir.ColRef{Type: a.Type, Collation: a.Collation})
	}
	return n
}

// Never assume a cardinality constraint that could eliminate counterexamples.
func atMostOneRow(q ir.Query) bool {
	switch n := q.(type) {
	case *ir.Values:
		return len(n.Rows) <= 1
	case *ir.Limit:
		return (n.Count != nil && *n.Count <= 1) || atMostOneRow(n.Input)
	case *ir.Aggregate:
		return len(n.GroupBy) == 0 || atMostOneRow(n.Input)
	case *ir.Project:
		return atMostOneRow(n.Input)
	case *ir.Filter:
		return atMostOneRow(n.Input)
	case *ir.Sort:
		return atMostOneRow(n.Input)
	case *ir.Rename:
		return atMostOneRow(n.Input)
	case *ir.With:
		return atMostOneRow(n.Main)
	}
	return false
}
