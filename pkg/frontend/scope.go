package frontend

import (
	"fmt"
	"strings"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

// Scope manages visible columns, aliases, CTEs, and outer scopes for static
// resolution and correlated-subquery detection.
type Scope struct {
	Schema *schema.Schema
	Outer  *Scope
	CTEs   map[string][]ir.Attr // lowercased CTE name -> output attrs
	Attrs  []ir.Attr            // visible columns in current FROM clause
	inWindow bool               // reject nested calls within the same SELECT block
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
			a.BitWidth, a.Precision, a.Scale = x.BitWidth, x.Precision, x.Scale
			a.Nullable = expressionNullable(x.Arg, input)
		default:
			a.Nullable = expressionNullable(item.Expr, input)
		}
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

	matches := findMatches(sc.Attrs, tl, cl)
	if len(matches) == 1 {
		idx := matches[0]
		a := sc.Attrs[idx]
		return ResolveResult{
			Col: &ir.ColRef{
				Index:      idx,
				OuterDepth: 0,
				Table:      a.Table,
				Name:       a.Name,
				Type:       a.Type,
				BitWidth:   a.BitWidth,
				Precision:  a.Precision,
				Scale:      a.Scale,
				Collation:  a.Collation,
			},
		}
	}
	if len(matches) > 1 {
		return ResolveResult{Ambiguous: true}
	}

	// Not found in current scope: walk enclosing tuple-bearing scopes for correlated references.
	depth := 0
	for outer := sc.Outer; outer != nil; outer = outer.Outer {
		if len(outer.Attrs) == 0 {
			continue
		}
		depth++
		om := findMatches(outer.Attrs, tl, cl)
		if len(om) == 1 {
			idx := om[0]
			a := outer.Attrs[idx]
			return ResolveResult{
				Correlated: true,
				Col: &ir.ColRef{
					Index:      idx,
					OuterDepth: depth,
					Table:      a.Table,
					Name:       a.Name,
					Type:       a.Type,
					BitWidth:   a.BitWidth,
					Precision:  a.Precision,
					Scale:      a.Scale,
					Collation:  a.Collation,
				},
			}
		}
		if len(om) > 1 {
			return ResolveResult{Ambiguous: true, Correlated: true}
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
		if tableLower != "" && a.Table != tableLower {
			continue
		}
		out = append(out, i)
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
		for _, a := range n.Args {
			if ContainsAgg(a) {
				return true
			}
		}
	}
	return false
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
	if len(groupBy) == 0 {
		return false
	}
	var target string
	{
		var sb strings.Builder
		writeExprKey(&sb, e)
		target = sb.String()
	}
	for _, g := range groupBy {
		var sb strings.Builder
		writeExprKey(&sb, g)
		if sb.String() == target {
			return true
		}
	}
	return false
}

func writeExprKey(b *strings.Builder, e ir.Expr) {
	if e == nil {
		return
	}
	switch n := e.(type) {
	case *ir.ColRef:
		fmt.Fprintf(b, "$%d", n.Index)
	case *ir.Literal:
		if n.IsNull {
			b.WriteString("NULL")
		} else {
			fmt.Fprintf(b, "L(%s:%d:%g:%q:%v:%q)", n.Type, n.IntVal, n.FloatVal, n.Exact, n.BoolVal, n.StrVal)
		}
	case *ir.UnaryExpr:
		fmt.Fprintf(b, "%s(", n.Op)
		writeExprKey(b, n.Arg)
		b.WriteString(")")
	case *ir.BinaryExpr:
		fmt.Fprintf(b, "(%s ", n.Op)
		writeExprKey(b, n.Left)
		b.WriteString(" ")
		writeExprKey(b, n.Right)
		b.WriteString(")")
	case *ir.CastExpr:
		b.WriteString("CAST(")
		writeExprKey(b, n.Arg)
		fmt.Fprintf(b, ",%s)", n.TargetType)
	case *ir.ParamRef:
		fmt.Fprintf(b, "P(%s)", n.Name)
	case *ir.FuncExpr:
		fmt.Fprintf(b, "UF(%s:", n.Name)
		for i, a := range n.Args {
			if i > 0 {
				b.WriteString(",")
			}
			writeExprKey(b, a)
		}
		b.WriteString(")")
	default:
		fmt.Fprintf(b, "%T", e)
	}
}
