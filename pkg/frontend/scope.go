package frontend

import (
	"fmt"
	"strings"

	"sqleql/pkg/ir"
	"sqleql/pkg/schema"
)

// Scope manages visible columns, aliases, CTEs, and outer scopes for static
// resolution and correlated-subquery detection.
type Scope struct {
	Schema *schema.Schema
	Outer  *Scope
	CTEs   map[string][]ir.Attr // lowercased CTE name -> output attrs
	Attrs  []ir.Attr            // visible columns in current FROM clause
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
			Table:    lower,
			Name:     strings.ToLower(c.Name),
			Type:     c.Type,
			Nullable: c.Nullable,
		}
	}
	return out, true
}

// ResolveResult captures column resolution outcome, including outer-scope correlation.
type ResolveResult struct {
	Col        *ir.ColRef
	Correlated bool
	Ambiguous  bool
	NotFound   bool
}

// ResolveColumn resolves an optionally qualified column reference against the current
// scope. If not found in the current scope, it checks enclosing scopes to detect
// correlated subqueries statically.
func (sc *Scope) ResolveColumn(table, col string) ResolveResult {
	tl := strings.ToLower(table)
	cl := strings.ToLower(col)

	matches := findMatches(sc.Attrs, tl, cl)
	if len(matches) == 1 {
		idx := matches[0]
		a := sc.Attrs[idx]
		return ResolveResult{
			Col: &ir.ColRef{
				Index: idx,
				Table: a.Table,
				Name:  a.Name,
				Type:  a.Type,
			},
		}
	}
	if len(matches) > 1 {
		return ResolveResult{Ambiguous: true}
	}

	// Not found in current scope: inspect outer scopes to detect correlation.
	for outer := sc.Outer; outer != nil; outer = outer.Outer {
		if len(findMatches(outer.Attrs, tl, cl)) > 0 {
			return ResolveResult{Correlated: true}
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
	case *ir.ExistsExpr, *ir.ScalarSubqueryExpr:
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
			fmt.Fprintf(b, "L(%s:%d:%g:%v:%s)", n.Type, n.IntVal, n.FloatVal, n.BoolVal, n.StrVal)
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
	default:
		fmt.Fprintf(b, "%T", e)
	}
}
