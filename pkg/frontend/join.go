package frontend

import (
	"fmt"
	"strings"

	"eql/pkg/dialect"
	"eql/pkg/ir"
	"eql/pkg/schema"
)

func newJoin(l comparisonLowerer, left, right ir.Query, jt ir.JoinType, lateral bool) *ir.Join {
	la, ra := left.OutputAttrs(), right.OutputAttrs()
	attrs := make([]ir.Attr, 0, len(la)+len(ra))
	for _, a := range la {
		if a.Table != "" && hasQualifier(ra, a.Table) {
			l.addBlocking(CodeAmbiguousColumn, CategorySchema, "JOIN",
				fmt.Sprintf("duplicate table alias %q", a.Table), "use distinct aliases for joined tables")
			return nil
		}
		a.Nullable = a.Nullable || jt == ir.JoinRight || jt == ir.JoinFull
		attrs = append(attrs, a)
	}
	for _, a := range ra {
		a.Nullable = a.Nullable || jt == ir.JoinLeft || jt == ir.JoinFull
		attrs = append(attrs, a)
	}
	return &ir.Join{Type: jt, Left: left, Right: right, Lateral: lateral, Attrs: attrs}
}

// mergeJoinKeys projects merged keys first while keeping qualified copies at
// their original positions relative to each table's other columns. This lets
// SELECT *, t.*, aliases and subsequent joins use the same scope lookup.
func mergeJoinKeys(l comparisonLowerer, d dialect.Dialect, j *ir.Join, using []string, alias string) ir.Query {
	left, right := j.Left.OutputAttrs(), j.Right.OutputAttrs()
	first, second := left, right
	firstStart, secondStart := 0, len(left)
	if d == dialect.MySQL && j.Type == ir.JoinRight {
		first, second = right, left
		firstStart, secondStart = len(left), 0
	}
	if alias != "" && hasQualifier(j.Attrs, alias) {
		l.addBlocking(CodeAmbiguousColumn, CategorySchema, "JOIN USING", "duplicate USING alias "+alias, "")
		return nil
	}
	keys := make(map[string]bool)
	natural := len(using) == 0
	for i, col := range using {
		col = strings.ToLower(col)
		if keys[col] {
			l.addBlocking(CodeAmbiguousColumn, CategorySchema, "JOIN USING", "duplicate USING column "+col, "")
			return nil
		}
		using[i], keys[col] = col, true
		if len(findMatches(left, "", col)) == 0 || len(findMatches(right, "", col)) == 0 {
			l.addBlocking(CodeUnknownColumn, CategorySchema, "JOIN USING",
				fmt.Sprintf("USING column %q not found on both sides of join", col), "")
			return nil
		}
	}
	// PostgreSQL follows the explicit USING list. MySQL takes keys in
	// table order, starting with the preserved side for RIGHT JOIN.
	if natural || d == dialect.MySQL {
		using = nil
		for _, a := range first {
			if !a.QualifiedOnly && (keys[a.Name] || (natural && len(findMatches(second, "", a.Name)) != 0)) {
				using = append(using, a.Name)
			}
		}
	}

	p := &ir.Project{Input: j}
	add := func(a ir.Attr, e ir.Expr) {
		p.Attrs = append(p.Attrs, a)
		p.Items = append(p.Items, ir.ProjectItem{Expr: e, Alias: a.Name, Type: a.Type})
	}
	var preds []ir.Expr
	for _, col := range using {
		li, ri := findMatches(left, "", col), findMatches(right, "", col)
		if len(li) != 1 || len(ri) != 1 {
			l.addBlocking(CodeAmbiguousColumn, CategorySchema, "JOIN USING",
				fmt.Sprintf("ambiguous join column %q", col), "")
			return nil
		}
		keys[col] = true
		la, ra := left[li[0]], right[ri[0]]
		a, b := attrRef(li[0], la), attrRef(len(left)+ri[0], ra)
		l.checkStringEq(a, b)
		preds = append(preds, boolBinary(ir.BinEq, a, b))
		attr, expr := la, ir.Expr(a)
		switch j.Type {
		case ir.JoinRight:
			attr, expr = ra, b
		case ir.JoinFull:
			attr.Nullable = la.Nullable || ra.Nullable
			expr = &ir.CoalesceExpr{Args: []ir.Expr{a, b}, Type: attr.Type}
		}
		if la.Type != ra.Type {
			// Do not guess dialect-specific equality and output coercions.
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "JOIN USING",
				fmt.Sprintf("different types for join key %q (%s and %s)", col, la.Type, ra.Type), "cast keys to the same type")
			return nil
		}
		attr.Table = alias
		add(attr, expr)
	}
	j.On = conjoin(preds)
	for _, span := range [][2]int{{firstStart, len(first)}, {secondStart, len(second)}} {
		for i := span[0]; i < span[0]+span[1]; i++ {
			a := j.Attrs[i]
			a.QualifiedOnly = a.QualifiedOnly || keys[a.Name]
			if a.QualifiedOnly && a.Table == "" {
				continue // anonymous merged key from a prior join
			}
			add(a, attrRef(i, a))
		}
	}
	return p
}

// A relation alias hides the original qualifiers, including the original
// left/right USING keys. Column aliases apply only to the visible outputs.
func renameRelation(l comparisonLowerer, q ir.Query, alias string, columns []string) ir.Query {
	items := wildcardItems(q.OutputAttrs(), "")
	if len(columns) > len(items) {
		l.addBlocking(CodeColumnCountMismatch, CategorySchema, "FROM", "too many column aliases", "")
		return nil
	}
	attrs := make([]ir.Attr, len(items))
	for i, item := range items {
		a := q.OutputAttrs()[item.Expr.(*ir.ColRef).Index]
		a.Table = alias
		if i < len(columns) {
			a.Name = strings.ToLower(columns[i])
			a.Label = columns[i]
		}
		attrs[i] = a
	}
	if len(items) != len(q.OutputAttrs()) {
		return &ir.Project{Input: q, Items: items, Attrs: attrs}
	}
	return &ir.Rename{Input: q, Alias: alias, Attrs: attrs}
}

func conjoin(preds []ir.Expr) ir.Expr {
	if len(preds) == 0 {
		return &ir.Literal{Type: schema.TypeBool, BoolVal: true}
	}
	cur := preds[0]
	for _, p := range preds[1:] {
		cur = boolBinary(ir.BinAnd, cur, p)
	}
	return cur
}
