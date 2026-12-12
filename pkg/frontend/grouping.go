package frontend

import (
	"fmt"
	"slices"

	pg_query "github.com/pganalyze/pg_query_go/v18"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

// Bound the number of copies of the relational input, including products of
// several independent grouping clauses. Check before expanding a CUBE.
const maxGroupingSets = 64

type groupingSets [][]ir.Expr

func (sets groupingSets) commonKeys(keys []ir.Expr) []ir.Expr {
	return slices.DeleteFunc(slices.Clone(keys), func(key ir.Expr) bool {
		return slices.ContainsFunc(sets, func(set []ir.Expr) bool { return !matchesAnyGroupBy(key, set) })
	})
}

func addKeys(dst []ir.Expr, keys ...ir.Expr) []ir.Expr {
	for _, key := range keys {
		if !matchesAnyGroupBy(key, dst) {
			dst = append(dst, key)
		}
	}
	return dst
}

// A composite element such as (a,b) is one unit of a rollup or cube.
func subtotalSets(units [][]ir.Expr, cube bool) groupingSets {
	sets := groupingSets{nil}
	for _, unit := range units {
		start := len(sets) - 1
		if cube {
			start = 0
		}
		if len(sets)*2-start > maxGroupingSets {
			return nil
		}
		for _, prior := range sets[start:] {
			sets = append(sets, addKeys(slices.Clone(prior), unit...))
		}
	}
	slices.Reverse(sets)
	return sets
}

func (l *pgLowerer) lowerGroupingSets(st *pg_query.SelectStmt, sc *Scope, items []ir.ProjectItem) ([]ir.Expr, groupingSets) {
	var keys []ir.Expr
	var expand func(*pg_query.Node) groupingSets
	expand = func(n *pg_query.Node) groupingSets {
		g := n.GetGroupingSet()
		if g == nil {
			nodes := []*pg_query.Node{n}
			if row := n.GetRowExpr(); row != nil && row.GetRowFormat() == pg_query.CoercionForm_COERCE_IMPLICIT_CAST {
				nodes = row.GetArgs()
			}
			var unit []ir.Expr
			for _, node := range nodes {
				ex := l.lowerGroupOrOrderExpr(node, sc, items, false)
				if ex == nil {
					return nil
				}
				if ContainsAgg(ex) || hasWindow(ex) {
					l.addBlocking(CodeInvalidGroupBy, CategorySchema, "GROUP BY", "aggregates and windows cannot appear in GROUP BY", "")
					return nil
				}
				unit = addKeys(unit, ex)
				keys = addKeys(keys, ex)
			}
			return groupingSets{unit}
		}
		var sub groupingSets
		for _, child := range g.GetContent() {
			next := expand(child)
			if next == nil || len(next)+len(sub) > maxGroupingSets {
				return nil
			}
			sub = append(sub, next...)
		}
		switch g.GetKind() {
		case pg_query.GroupingSetKind_GROUPING_SET_EMPTY:
			return groupingSets{nil}
		case pg_query.GroupingSetKind_GROUPING_SET_SETS:
			return sub
		case pg_query.GroupingSetKind_GROUPING_SET_ROLLUP, pg_query.GroupingSetKind_GROUPING_SET_CUBE:
			return subtotalSets(sub, g.GetKind() == pg_query.GroupingSetKind_GROUPING_SET_CUBE)
		default:
			return nil
		}
	}
	sets := groupingSets{nil}
	for _, node := range st.GetGroupClause() {
		choices := expand(node)
		if len(choices) == 0 || len(sets)*len(choices) > maxGroupingSets {
			if !l.hasBlocking() {
				l.addBlocking(CodeGroupingSets, CategoryUnsupported, "GROUP BY", fmt.Sprintf("unsupported grouping or expansion exceeds %d grouping sets", maxGroupingSets), "")
			}
			return nil, nil
		}
		var product groupingSets
		for _, prefix := range sets {
			for _, choice := range choices {
				product = append(product, addKeys(slices.Clone(prefix), choice...))
			}
		}
		sets = product
	}
	if st.GetGroupDistinct() {
		var unique groupingSets
		for _, set := range sets {
			if !slices.ContainsFunc(unique, func(other []ir.Expr) bool {
				return len(other) == len(set) && !slices.ContainsFunc(set, func(k ir.Expr) bool { return !matchesAnyGroupBy(k, other) })
			}) {
				unique = append(unique, set)
			}
		}
		sets = unique
	}
	return keys, sets
}

// GROUPING is a compile-time marker only. It must be replaced by a bit mask
// per branch before IR reaches the encoder (actual NULLs have bit 0).
const groupingMarker = "\x00grouping"

func (sc *Scope) grouping(argc int, lower func(int) ir.Expr) ir.Expr {
	args := make([]ir.Expr, argc)
	for i := range args {
		args[i] = lower(i)
		if args[i] == nil {
			return nil
		}
	}
	sc.hasGrouping = true
	return &ir.FuncExpr{Name: groupingMarker, Args: args, Type: schema.TypeInt}
}

// Move grouped leaves below a projection. Aggregates always see the original
// rows; only grouping keys missing from a branch become NULL. This also keeps
// window evaluation above HAVING and above the UNION ALL of all branches.
func (sc *Scope) groupedQuery(agg *ir.Aggregate, sets groupingSets) (ir.Query, error) {
	if len(sets) == 1 && !sc.hasGrouping && !slices.ContainsFunc(agg.Items, func(it ir.ProjectItem) bool { return hasWindow(it.Expr) }) {
		return agg, nil
	}
	var leaves []ir.Expr
	var err error
	var rebase func(ir.Expr) ir.Expr
	rebase = func(ex ir.Expr) ir.Expr {
		if ex == nil || err != nil {
			return ex
		}
		_, aggregate := ex.(*ir.AggExpr)
		col, column := ex.(*ir.ColRef)
		fn, function := ex.(*ir.FuncExpr)
		mask := function && fn.Name == groupingMarker
		if mask {
			for _, key := range fn.Args {
				if !matchesAnyGroupBy(key, agg.GroupBy) {
					err = fmt.Errorf("GROUPING arguments must be GROUP BY expressions")
					return ex
				}
			}
		}
		if mask || aggregate || column && col.OuterDepth == 0 || matchesAnyGroupBy(ex, agg.GroupBy) {
			idx := slices.IndexFunc(leaves, func(old ir.Expr) bool { return sameExpr(old, ex) })
			if idx < 0 {
				idx = len(leaves)
				leaves = append(leaves, ex)
			}
			return &ir.ColRef{Index: idx, Type: ex.ExprType()}
		}
		switch ex.(type) {
		case *ir.ExistsExpr, *ir.ScalarSubqueryExpr, *ir.InSubqueryExpr:
			err = fmt.Errorf("subqueries in grouped window or grouping set projections are unsupported")
			return ex
		}
		return mapGroupChildren(ex, rebase)
	}
	items := slices.Clone(agg.Items)
	for i := range items {
		items[i].Expr = rebase(items[i].Expr)
	}
	having := rebase(agg.Having)
	if err != nil {
		return nil, err
	}
	attrs := make([]ir.Attr, len(leaves))
	for i, leaf := range leaves {
		attrs[i] = ir.Attr{Type: leaf.ExprType(), Nullable: expressionNullable(leaf, agg.Input.OutputAttrs())}
		if fn, ok := leaf.(*ir.FuncExpr); ok && fn.Name == groupingMarker {
			attrs[i].Nullable = false
		}
	}
	var input ir.Query
	for _, set := range sets {
		branch := make([]ir.ProjectItem, len(leaves))
		for i, leaf := range leaves {
			if fn, ok := leaf.(*ir.FuncExpr); ok && fn.Name == groupingMarker {
				var bits int64
				for _, key := range fn.Args {
					bits <<= 1
					if !matchesAnyGroupBy(key, set) {
						bits |= 1
					}
				}
				leaf = &ir.Literal{Type: schema.TypeInt, IntVal: bits}
			} else if matchesAnyGroupBy(leaf, agg.GroupBy) && !matchesAnyGroupBy(leaf, set) {
				leaf = &ir.Literal{Type: leaf.ExprType(), IsNull: true}
				attrs[i].Nullable = true
			}
			branch[i] = ir.ProjectItem{Expr: leaf, Type: leaf.ExprType()}
		}
		q := &ir.Aggregate{Input: agg.Input, GroupBy: set, Items: branch, Attrs: attrs}
		if input == nil {
			input = q
		} else {
			input = &ir.SetOp{Op: ir.SetUnionAll, Left: input, Right: q, Attrs: attrs}
		}
	}
	if having != nil {
		input = &ir.Filter{Input: input, Pred: having}
	}
	// Omitted keys become NULL even for NOT NULL source columns. Compute
	// output nullability after rebasing, so COUNT and COALESCE stay precise.
	for i, a := range projectAttrs(items, attrs) {
		agg.Attrs[i].Nullable = a.Nullable
	}
	return &ir.Project{Input: input, Items: items, Attrs: agg.Attrs, Distinct: agg.Distinct}, nil
}

func hasWindow(ex ir.Expr) bool {
	if _, ok := ex.(*ir.WindowExpr); ok {
		return true
	}
	found := false
	mapGroupChildren(ex, func(child ir.Expr) ir.Expr {
		found = found || hasWindow(child)
		return child
	})
	return found
}

// Copy on rewrite: a projected expression may also be referenced by a GROUP
// BY ordinal or alias and must not be mutated in place.
func mapGroupChildren(ex ir.Expr, f func(ir.Expr) ir.Expr) ir.Expr {
	list := func(args []ir.Expr) []ir.Expr {
		result := slices.Clone(args)
		for i := range result {
			result[i] = f(result[i])
		}
		return result
	}
	switch n := ex.(type) {
	case *ir.UnaryExpr:
		c := *n
		c.Arg = f(n.Arg)
		return &c
	case *ir.BinaryExpr:
		c := *n
		c.Left, c.Right = f(n.Left), f(n.Right)
		return &c
	case *ir.CaseExpr:
		c := *n
		c.Whens = slices.Clone(n.Whens)
		for i, when := range n.Whens {
			c.Whens[i] = ir.CaseWhen{Cond: f(when.Cond), Result: f(when.Result)}
		}
		c.Else = f(n.Else)
		return &c
	case *ir.CoalesceExpr:
		c := *n
		c.Args = list(n.Args)
		return &c
	case *ir.NullIfExpr:
		c := *n
		c.Left, c.Right = f(n.Left), f(n.Right)
		return &c
	case *ir.CastExpr:
		c := *n
		c.Arg = f(n.Arg)
		return &c
	case *ir.RoundExpr:
		c := *n
		c.Arg = f(n.Arg)
		return &c
	case *ir.FuncExpr:
		c := *n
		c.Args = list(n.Args)
		return &c
	case *ir.ArrayAnyExpr:
		c := *n
		c.Elem = f(n.Elem)
		return &c
	case *ir.InListExpr:
		c := *n
		c.Expr, c.List = f(n.Expr), list(n.List)
		return &c
	case *ir.WindowExpr:
		c := *n
		c.Arg, c.Default = f(n.Arg), f(n.Default)
		c.PartitionBy, c.OrderBy = list(n.PartitionBy), slices.Clone(n.OrderBy)
		for i := range c.OrderBy {
			c.OrderBy[i].Expr = f(c.OrderBy[i].Expr)
		}
		return &c
	}
	return ex
}
