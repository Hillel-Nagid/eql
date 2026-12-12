package frontend

import (
	"fmt"
	"reflect"
	"slices"
	"strings"

	"eql/pkg/dialect"
	"eql/pkg/ir"
	"eql/pkg/schema"
)

// Scope manages visible columns, aliases, CTEs, and outer scopes for static
// resolution and correlated-subquery detection.
type Scope struct {
	Schema      *schema.Schema
	Outer       *Scope
	CTEs        map[string][]ir.Attr // lowercased CTE name -> output attrs
	Attrs       []ir.Attr            // visible columns in current FROM clause
	inWindow    bool                 // reject nested calls within the same SELECT block
	hasGrouping bool                 // GROUPING(...) needs a per-set mask
}

func NewRootScope(s *schema.Schema) *Scope {
	return &Scope{
		Schema: s,
		CTEs:   make(map[string][]ir.Attr),
	}
}

func (sc *Scope) Child() *Scope {
	ctes := make(map[string][]ir.Attr, len(sc.CTEs))
	for k, v := range sc.CTEs {
		ctes[k] = v
	}
	return &Scope{
		Schema: sc.Schema,
		Outer:  sc,
		CTEs:   ctes,
	}
}

// LookupTable resolves a table or CTE name in scope and returns its attributes.
func (sc *Scope) LookupTable(name string) ([]ir.Attr, bool) {
	lower := strings.ToLower(name)
	if attrs, ok := sc.CTEs[lower]; ok {
		cp := make([]ir.Attr, len(attrs))
		copy(cp, attrs)
		return cp, true
	}
	if sc.Schema == nil {
		return nil, false
	}
	tbl, ok := sc.Schema.TableByName(name)
	if !ok {
		return nil, false
	}
	out := make([]ir.Attr, len(tbl.Columns))
	for i, c := range tbl.Columns {
		out[i] = ir.Attr{
			Table:     lower,
			Name:      strings.ToLower(c.Name),
			Label:     c.Name,
			RawType:   c.RawType,
			Type:      c.Type,
			Nullable:  c.Nullable,
			BitWidth:  c.BitWidth,
			Unsigned:  c.Unsigned,
			Precision: c.Precision,
			Scale:     c.Scale,
			Collation: c.Collation,
		}
	}
	return out, true
}

// Projected columns retain the metadata that callers observe. A derived table
// must not erase precision, widths or nullability on a direct column reference.
func projectAttrs(items []ir.ProjectItem, input []ir.Attr) []ir.Attr {
	attrs := make([]ir.Attr, len(items))
	for i, item := range items {
		a := ir.Attr{Nullable: true, Type: item.Type}
		switch x := item.Expr.(type) {
		case *ir.ColRef:
			if x.OuterDepth == 0 && x.Index >= 0 && x.Index < len(input) {
				a = input[x.Index]
			}
		case *ir.CastExpr:
			a.BitWidth, a.Precision, a.Scale, a.Unsigned = x.BitWidth, x.Precision, x.Scale, x.Unsigned
			a.Nullable = expressionNullable(x.Arg, input)
		default:
			a.Nullable = expressionNullable(item.Expr, input)
		}
		// USING hides the original keys only inside the join. Once selected
		// explicitly (including via t.*), they are ordinary output columns.
		a.QualifiedOnly = false
		a.Name = item.Alias
		if item.Label != "" {
			a.Label = item.Label
		} else if a.Label == "" {
			a.Label = item.Alias
		}
		attrs[i] = a
	}
	return attrs
}

func expressionNullable(e ir.Expr, input []ir.Attr) bool {
	switch x := e.(type) {
	case *ir.ColRef:
		if x.OuterDepth == 0 && x.Index >= 0 && x.Index < len(input) {
			return input[x.Index].Nullable
		}
	case *ir.Literal:
		return x.IsNull
	case *ir.ParamRef:
		return x.Nullable
	case *ir.AggExpr:
		return x.Func != ir.AggCount
	case *ir.WindowExpr:
		return x.Func != ir.WinRowNumber && x.Func != ir.WinRank && x.Func != ir.WinDenseRank && x.Func != ir.WinCount
	case *ir.ExistsExpr:
		return false
	case *ir.CoalesceExpr:
		for _, arg := range x.Args {
			if !expressionNullable(arg, input) {
				return false
			}
		}
	case *ir.UnaryExpr:
		return (x.Op == ir.UnaryNeg || x.Op == ir.UnaryAbs || x.Op == ir.UnaryNot) && expressionNullable(x.Arg, input)
	}
	return true
}

// ResolveResult captures column resolution outcome, including outer-scope correlation.
type ResolveResult struct {
	Col        *ir.ColRef
	Correlated bool
	Ambiguous  bool
	NotFound   bool
}

// ResolveColumn resolves an optionally qualified column reference against the current
// scope. If not found in the current scope, it walks enclosing tuple-bearing scopes
// and returns a correlated ColRef with OuterDepth >= 1.
func (sc *Scope) ResolveColumn(table, col string) ResolveResult {
	tl := strings.ToLower(table)
	cl := strings.ToLower(col)

	depth := 0
	for scope := sc; scope != nil; scope = scope.Outer {
		if scope != sc {
			if scope.Attrs == nil {
				continue
			}
			depth++
		}
		matches := findMatches(scope.Attrs, tl, cl)
		if len(matches) > 1 {
			return ResolveResult{Ambiguous: true, Correlated: depth > 0}
		}
		if len(matches) == 1 {
			i := matches[0]
			ref := attrRef(i, scope.Attrs[i])
			ref.OuterDepth = depth
			return ResolveResult{Col: ref, Correlated: depth > 0}
		}
		// A local table alias shadows the outer one even for a missing column.
		if tl != "" && hasQualifier(scope.Attrs, tl) {
			break
		}
	}

	return ResolveResult{NotFound: true}
}

func findMatches(attrs []ir.Attr, tableLower, colLower string) []int {
	var out []int
	for i, a := range attrs {
		if a.Name != colLower {
			continue
		}
		if !visibleAttr(a, tableLower) {
			continue
		}
		out = append(out, i)
	}
	return out
}

func visibleAttr(a ir.Attr, table string) bool {
	if table == "" {
		return !a.QualifiedOnly
	}
	return a.Table == table
}

func hasQualifier(attrs []ir.Attr, name string) bool {
	for _, a := range attrs {
		if a.Table == name {
			return true
		}
	}
	return false
}

func attrRef(i int, a ir.Attr) *ir.ColRef {
	return &ir.ColRef{
		Index: i, Table: a.Table, Name: a.Name, Type: a.Type,
		BitWidth: a.BitWidth, Unsigned: a.Unsigned, Precision: a.Precision, Scale: a.Scale, Collation: a.Collation,
	}
}

func wildcardItems(attrs []ir.Attr, table string) []ir.ProjectItem {
	var out []ir.ProjectItem
	for i, a := range attrs {
		if visibleAttr(a, table) {
			out = append(out, ir.ProjectItem{Expr: attrRef(i, a), Alias: a.Name, Type: a.Type})
		}
	}
	return out
}

// FormatColName formats an optionally qualified column name for error messages.
func FormatColName(table, col string) string {
	if table == "" {
		return col
	}
	return fmt.Sprintf("%s.%s", table, col)
}

// ContainsAgg reports whether an IR expression contains any aggregate function call.
func ContainsAgg(e ir.Expr) bool {
	if e == nil {
		return false
	}
	switch n := e.(type) {
	case *ir.AggExpr:
		return true
	case *ir.UnaryExpr:
		return ContainsAgg(n.Arg)
	case *ir.BinaryExpr:
		return ContainsAgg(n.Left) || ContainsAgg(n.Right)
	case *ir.CaseExpr:
		for _, w := range n.Whens {
			if ContainsAgg(w.Cond) || ContainsAgg(w.Result) {
				return true
			}
		}
		return ContainsAgg(n.Else)
	case *ir.CoalesceExpr:
		for _, a := range n.Args {
			if ContainsAgg(a) {
				return true
			}
		}
	case *ir.NullIfExpr:
		return ContainsAgg(n.Left) || ContainsAgg(n.Right)
	case *ir.CastExpr:
		return ContainsAgg(n.Arg)
	case *ir.RoundExpr:
		return ContainsAgg(n.Arg)
	case *ir.WindowExpr:
		if ContainsAgg(n.Arg) || ContainsAgg(n.Default) {
			return true
		}
		for _, p := range n.PartitionBy {
			if ContainsAgg(p) {
				return true
			}
		}
		for _, o := range n.OrderBy {
			if ContainsAgg(o.Expr) {
				return true
			}
		}
		return false
	case *ir.InListExpr:
		if ContainsAgg(n.Expr) {
			return true
		}
		for _, item := range n.List {
			if ContainsAgg(item) {
				return true
			}
		}
	case *ir.InSubqueryExpr:
		for _, ex := range n.Exprs {
			if ContainsAgg(ex) {
				return true
			}
		}
	case *ir.ArrayAnyExpr:
		return ContainsAgg(n.Elem)
	case *ir.FuncExpr:
		if n.Name == groupingMarker {
			return true
		}
		for _, a := range n.Args {
			if ContainsAgg(a) {
				return true
			}
		}
	}
	return false
}

// groupDependencies returns validation-only columns; never add these to the
// actual group key. A complete PK determines a base row in either dialect;
// MySQL also recognizes UNIQUE keys whose columns are all NOT NULL. Trace
// scans by position (not alias), stopping at derived tables and CTEs.
func (sc *Scope) groupDependencies(from ir.Query, keys []ir.Expr, d dialect.Dialect) []ir.Expr {
	if len(keys) == 0 || sc.Schema == nil {
		return nil
	}
	var deps []ir.Expr
	var visit func(ir.Query, int)
	visit = func(q ir.Query, start int) {
		switch n := q.(type) {
		case *ir.Join:
			visit(n.Left, start)
			visit(n.Right, start+len(n.Left.OutputAttrs()))
		case *ir.Scan:
			if _, cte := sc.CTEs[n.Table]; cte {
				return
			}
			tbl, ok := sc.Schema.TableByName(n.Table)
			if !ok || len(tbl.Columns) != len(n.Attrs) {
				return
			}
			for _, c := range sc.Schema.Constraints {
				if !strings.EqualFold(c.Table, n.Table) || len(c.Columns) == 0 {
					continue
				}
				if c.Kind != schema.ConstraintPrimaryKey && !(d == dialect.MySQL && c.Kind == schema.ConstraintUnique) {
					continue
				}
				missing := slices.ContainsFunc(c.Columns, func(name string) bool {
					_, idx, found := tbl.ColumnByName(name)
					return !found || !sc.Schema.IsNotNull(n.Table, name) || !matchesAnyGroupBy(&ir.ColRef{Index: start + idx}, keys)
				})
				if !missing {
					for i, a := range n.Attrs {
						deps = append(deps, &ir.ColRef{Index: start + i, Type: a.Type})
					}
					return
				}
			}
		}
	}
	visit(from, 0)
	return deps
}

// ValidateGroupByExpr verifies standard SQL / VeriEQL Paper §3.2 GROUP BY rules:
// any ColRef appearing outside an aggregate function must match one of the GROUP BY expressions.
func ValidateGroupByExpr(e ir.Expr, groupBy []ir.Expr) (badCol string, ok bool) {
	if e == nil {
		return "", true
	}
	if matchesAnyGroupBy(e, groupBy) {
		return "", true
	}
	switch n := e.(type) {
	case *ir.AggExpr:
		// Inside aggregate, any base column is valid (nested aggregates are checked separately).
		return "", true
	case *ir.Literal:
		return "", true
	case *ir.ColRef:
		if n.OuterDepth > 0 {
			return "", true
		}
		return FormatColName(n.Table, n.Name), false
	case *ir.UnaryExpr:
		return ValidateGroupByExpr(n.Arg, groupBy)
	case *ir.BinaryExpr:
		if bad, ok := ValidateGroupByExpr(n.Left, groupBy); !ok {
			return bad, false
		}
		return ValidateGroupByExpr(n.Right, groupBy)
	case *ir.CaseExpr:
		for _, w := range n.Whens {
			if bad, ok := ValidateGroupByExpr(w.Cond, groupBy); !ok {
				return bad, false
			}
			if bad, ok := ValidateGroupByExpr(w.Result, groupBy); !ok {
				return bad, false
			}
		}
		return ValidateGroupByExpr(n.Else, groupBy)
	case *ir.CoalesceExpr:
		for _, a := range n.Args {
			if bad, ok := ValidateGroupByExpr(a, groupBy); !ok {
				return bad, false
			}
		}
		return "", true
	case *ir.NullIfExpr:
		if bad, ok := ValidateGroupByExpr(n.Left, groupBy); !ok {
			return bad, false
		}
		return ValidateGroupByExpr(n.Right, groupBy)
	case *ir.CastExpr:
		return ValidateGroupByExpr(n.Arg, groupBy)
	case *ir.RoundExpr:
		return ValidateGroupByExpr(n.Arg, groupBy)
	case *ir.WindowExpr:
		if bad, ok := ValidateGroupByExpr(n.Arg, groupBy); !ok {
			return bad, false
		}
		if bad, ok := ValidateGroupByExpr(n.Default, groupBy); !ok {
			return bad, false
		}
		for _, p := range n.PartitionBy {
			if bad, ok := ValidateGroupByExpr(p, groupBy); !ok {
				return bad, false
			}
		}
		for _, o := range n.OrderBy {
			if bad, ok := ValidateGroupByExpr(o.Expr, groupBy); !ok {
				return bad, false
			}
		}
		return "", true
	case *ir.InListExpr:
		if bad, ok := ValidateGroupByExpr(n.Expr, groupBy); !ok {
			return bad, false
		}
		for _, item := range n.List {
			if bad, ok := ValidateGroupByExpr(item, groupBy); !ok {
				return bad, false
			}
		}
		return "", true
	case *ir.InSubqueryExpr:
		for _, ex := range n.Exprs {
			if bad, ok := ValidateGroupByExpr(ex, groupBy); !ok {
				return bad, false
			}
		}
		return "", true
	case *ir.ExistsExpr, *ir.ScalarSubqueryExpr, *ir.ParamRef, *ir.ArrayCardinalityExpr:
		return "", true
	case *ir.ArrayAnyExpr:
		return ValidateGroupByExpr(n.Elem, groupBy)
	case *ir.FuncExpr:
		for _, a := range n.Args {
			if bad, ok := ValidateGroupByExpr(a, groupBy); !ok {
				return bad, false
			}
		}
		return "", true
	}
	return "", true
}

func matchesAnyGroupBy(e ir.Expr, groupBy []ir.Expr) bool {
	for _, g := range groupBy {
		if sameExpr(e, g) {
			return true
		}
	}
	return false
}

// Within a single scope column identity is positional. For compounds compare
// the full expression, not a node-kind fallback which conflates e.g. two CASEs.
func sameExpr(a, b ir.Expr) bool {
	if ca, ok := a.(*ir.ColRef); ok {
		cb, ok := b.(*ir.ColRef)
		return ok && ca.Index == cb.Index && ca.OuterDepth == cb.OuterDepth
	}
	return reflect.DeepEqual(a, b)
}
