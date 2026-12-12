package frontend

import (
	"fmt"
	"slices"
	"strings"

	pg_query "github.com/pganalyze/pg_query_go/v18"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

// DISTINCT ON follows ORDER BY's name/ordinal rules, including preferring
// a SELECT alias over a same-named input column. Keep non-output keys hidden.
func (l *pgLowerer) distinctKeys(nodes []*pg_query.Node, sc *Scope, items *[]ir.ProjectItem, grouped bool, allowed []ir.Expr) []ir.Expr {
	visible := *items
	var keys []ir.Expr
	for _, node := range nodes {
		var ex ir.Expr
		if pos, ok := pgExtractIntConst(node); ok {
			if pos < 1 || pos > int64(len(visible)) {
				l.addBlocking(CodeDistinctOn, CategorySchema, "DISTINCT ON", "DISTINCT ON position is out of range", "")
				return nil
			}
			ex = visible[pos-1].Expr
		} else if cr := node.GetColumnRef(); cr != nil && len(cr.GetFields()) == 1 {
			name := cr.GetFields()[0].GetString_().GetSval()
			for _, it := range visible {
				if strings.EqualFold(name, it.Alias) {
					if ex != nil && !sameExpr(ex, it.Expr) {
						l.addBlocking(CodeAmbiguousColumn, CategorySchema, "DISTINCT ON", fmt.Sprintf("ambiguous name %q", name), "")
						return nil
					}
					ex = it.Expr
				}
			}
		}
		if ex == nil {
			ex = l.lowerExpr(node, sc, grouped)
			if ex == nil {
				return nil
			}
			if grouped {
				if bad, ok := ValidateGroupByExpr(ex, allowed); !ok {
					l.addBlocking(CodeInvalidGroupBy, CategorySchema, "DISTINCT ON", fmt.Sprintf("ungrouped column %q", bad), "")
					return nil
				}
			}
		}
		idx := slices.IndexFunc(*items, func(it ir.ProjectItem) bool { return sameExpr(it.Expr, ex) })
		if idx < 0 {
			idx = len(*items)
			*items = append(*items, ir.ProjectItem{Expr: ex, Alias: fmt.Sprintf("__distinct_%d", idx), Type: ex.ExprType()})
		}
		ref := &ir.ColRef{Index: idx, Type: ex.ExprType()}
		if !matchesAnyGroupBy(ref, keys) {
			keys = append(keys, ref)
		}
	}
	return keys
}

// Compute row numbers over the already projected rows (after any aggregates
// or other window functions), filter to the first row per key, then let the
// caller apply final ordering, LIMIT and hidden-column removal.
func (l *pgLowerer) distinctOn(input ir.Query, keys []ir.Expr, order []ir.OrderKey, items []ir.ProjectItem) ir.Query {
	seen := make([]bool, len(keys))
	for _, o := range order {
		ex := items[o.Expr.(*ir.ColRef).Index].Expr
		idx := slices.IndexFunc(keys, func(k ir.Expr) bool {
			return sameExpr(ex, items[k.(*ir.ColRef).Index].Expr)
		})
		if idx < 0 {
			if slices.Contains(seen, false) {
				l.addBlocking(CodeDistinctOn, CategorySchema, "DISTINCT ON", "DISTINCT ON expressions must match the initial ORDER BY expressions", "")
				return nil
			}
			break
		}
		seen[idx] = true
	}
	l.profile.HasWindowFunctions = true
	l.issues = append(l.issues, windowTiesIssue(l.queryID, "DISTINCT ON"))
	attrs := input.OutputAttrs()
	proj := make([]ir.ProjectItem, len(attrs), len(attrs)+1)
	for i, a := range attrs {
		proj[i] = ir.ProjectItem{Expr: &ir.ColRef{Index: i, Type: a.Type}, Alias: a.Name, Type: a.Type}
	}
	rn := &ir.WindowExpr{Func: ir.WinRowNumber, Type: schema.TypeInt, PartitionBy: keys, OrderBy: order}
	ranked := &ir.Project{
		Input: input, Items: append(proj, ir.ProjectItem{Expr: rn, Type: schema.TypeInt}),
		Attrs: append(slices.Clone(attrs), ir.Attr{Type: schema.TypeInt}),
	}
	return &ir.Filter{Input: ranked, Pred: &ir.BinaryExpr{
		Op: ir.BinEq, Type: schema.TypeBool, Left: &ir.ColRef{Index: len(attrs), Type: schema.TypeInt},
		Right: &ir.Literal{Type: schema.TypeInt, IntVal: 1},
	}}
}
