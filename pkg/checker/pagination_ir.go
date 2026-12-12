package checker

import (
	"fmt"
	"strings"

	"eql/pkg/frontend"
	"eql/pkg/ir"
	"eql/pkg/schema"
)

// pageQuery is an ordered endpoint before slicing. order contains projected
// column positions, not input positions (SELECT aliases may reorder columns).
type pageQuery struct {
	rows   ir.Query
	order  []int
	params map[string]*ir.ParamRef
}

func pageIssue(query string, code frontend.DiagnosticCode, category frontend.Category, message string) *frontend.Issue {
	return &frontend.Issue{
		Query: query, Code: code, Category: category, Severity: frontend.SeverityBlocking,
		Feature: "PAGINATION", Message: message,
	}
}

// The order must be total. A stable sort in the encoder is not evidence that
// the database would break ties the same way on independent requests.
func parsePageQuery(id string, q ir.Query, s *schema.Schema, size int) (pageQuery, *frontend.Issue) {
	var page pageQuery
	unsupported := func(message string) (pageQuery, *frontend.Issue) {
		return page, pageIssue(id, frontend.CodeUnsupportedExpr, frontend.CategoryUnsupported, message)
	}
	// Qualified ORDER BY expressions are carried in hidden project columns.
	strip, _ := q.(*ir.Project)
	if strip != nil {
		q = strip.Input
	}
	limit, _ := q.(*ir.Limit)
	if limit != nil {
		if limit.Count != nil && *limit.Count != int64(size) {
			return page, pageIssue(id, "PAGE_SIZE_MISMATCH", frontend.CategorySemantics, "LIMIT must agree with page_size")
		}
		if limit.Offset != 0 || (id != "q_offset" && limit.OffsetExpr != nil) {
			return unsupported("only q_offset may use a variable OFFSET; the endpoint must start at offset zero")
		}
		q = limit.Input
	}
	sort, ok := q.(*ir.Sort)
	if !ok || len(sort.Keys) == 0 {
		return page, pageIssue(id, frontend.CodeLimitWithoutOrderBy, frontend.CategorySemantics, "pagination requires a top-level ORDER BY")
	}
	project, ok := sort.Input.(*ir.Project)
	if !ok || project.Distinct {
		return unsupported("expected an ordered projection of a single table")
	}
	page.rows = sort
	if strip != nil {
		trim := *strip
		trim.Input = sort
		page.rows = &trim
	}
	page.params = make(map[string]*ir.ParamRef)
	input := project.Input
	if filter, ok := input.(*ir.Filter); ok {
		if !pageParams(filter.Pred, page.params) {
			return unsupported("unsupported expression in page filter")
		}
		input = filter.Input
	}
	scan, ok := input.(*ir.Scan)
	if !ok {
		return unsupported("pagination requires a single base table without joins or subqueries")
	}
	for _, item := range project.Items {
		if !pageParams(item.Expr, page.params) {
			return unsupported("unsupported expression in page projection")
		}
	}
	if limit != nil {
		seen := make(map[string]bool)
		for _, expr := range []ir.Expr{limit.CountExpr, limit.OffsetExpr} {
			if p, ok := expr.(*ir.ParamRef); ok {
				if seen[p.Name] || page.params[p.Name] != nil {
					return unsupported("LIMIT and OFFSET parameters must be dedicated to slicing")
				}
				seen[p.Name] = true
			}
		}
	}
	ordered := make(map[string]bool)
	for _, key := range sort.Keys {
		ref, ok := key.Expr.(*ir.ColRef)
		if !ok {
			return unsupported("ORDER BY must use projected columns")
		}
		col, ok := project.Items[ref.Index].Expr.(*ir.ColRef)
		if !ok || (col.Type != schema.TypeInt && col.Type != schema.TypeDate && col.Type != schema.TypeTimestamp) {
			return unsupported("ORDER BY requires projected integer, date or timestamp columns")
		}
		pos := ref.Index
		if pos >= len(page.rows.OutputAttrs()) {
			pos = -1
			for i := range page.rows.OutputAttrs() {
				if c, ok := project.Items[i].Expr.(*ir.ColRef); ok && c.Index == col.Index {
					pos = i
					break
				}
			}
			if pos < 0 {
				return unsupported("project each ORDER BY column so it can be used as a cursor")
			}
		}
		page.order = append(page.order, pos)
		ordered[strings.ToLower(col.Name)] = true
	}
	for _, c := range s.Constraints {
		if !strings.EqualFold(c.Table, scan.Table) || len(c.Columns) == 0 ||
			(c.Kind != schema.ConstraintPrimaryKey && c.Kind != schema.ConstraintUnique) {
			continue
		}
		unique := true
		for _, col := range c.Columns {
			if !ordered[strings.ToLower(col)] || (!c.NullsNotDistinct && !s.IsNotNull(scan.Table, col)) {
				unique = false
				break
			}
		}
		if unique {
			return page, nil
		}
	}
	return page, pageIssue(id, frontend.CodeOrderByTiesCaveat, frontend.CategoryUnsupported,
		"ORDER BY needs a unique tie-breaker (primary key or non-null unique key)")
}

// Check all parameter uses before replacing a LIMIT/OFFSET with a page slice.
// Fail closed on expressions whose parameters or ordering we cannot track.
func pageParams(e ir.Expr, params map[string]*ir.ParamRef) bool {
	switch n := e.(type) {
	case *ir.Literal, *ir.ColRef:
		return true
	case *ir.ParamRef:
		params[n.Name] = n
		return !n.IsArray
	case *ir.UnaryExpr:
		return pageParams(n.Arg, params)
	case *ir.BinaryExpr:
		return pageParams(n.Left, params) && pageParams(n.Right, params)
	case *ir.CastExpr:
		return pageParams(n.Arg, params)
	default:
		return false
	}
}

func pageSlice(rows ir.Query, offset, count int) ir.Query {
	n := int64(count)
	return &ir.Limit{Input: rows, Offset: int64(offset), Count: &n}
}

type pageCursor struct {
	index int
	param string
}

func bindPageCursor(req PaginationRequest, base, first, next pageQuery) ([]pageCursor, *frontend.Issue) {
	invalid := func(message string) ([]pageCursor, *frontend.Issue) {
		return nil, pageIssue("q_keyset", "INVALID_CURSOR", frontend.CategorySemantics, message)
	}
	if len(req.CursorParams) != 0 && len(req.CursorParams) != len(req.CursorColumns) {
		return invalid("cursor_params and cursor_columns must have the same length")
	}
	if len(req.CursorColumns) == 0 {
		return invalid("cursor_columns must name the projected ORDER BY columns")
	}
	seen := make(map[string]bool)
	var cursor []pageCursor
	for i, name := range req.CursorColumns {
		name = strings.TrimSpace(name)
		param := fmt.Sprintf("$%d", i+1)
		if len(req.CursorParams) != 0 {
			param = strings.TrimPrefix(strings.ToLower(strings.TrimSpace(req.CursorParams[i])), ":")
		}
		if param == "" || seen[param] || base.params[param] != nil || first.params[param] != nil {
			return invalid("cursor parameters must be distinct from each other and shared filters")
		}
		seen[param] = true
		index := -1
		for j, attr := range base.rows.OutputAttrs() {
			if strings.EqualFold(attr.Name, name) {
				if index != -1 {
					return invalid(fmt.Sprintf("ambiguous cursor column %q", name))
				}
				index = j
			}
		}
		if index < 0 || !strings.EqualFold(first.rows.OutputAttrs()[index].Name, name) ||
			!strings.EqualFold(next.rows.OutputAttrs()[index].Name, name) {
			return invalid(fmt.Sprintf("cursor column %q must be projected at the same position in all queries", name))
		}
		if i >= len(base.order) || base.order[i] != index {
			return invalid("cursor_columns must follow the reference ORDER BY")
		}
		cursor = append(cursor, pageCursor{index: index, param: param})
	}
	// Keep filter values fixed across pages. In particular, a typo in a
	// cursor name must not accidentally turn it into a free SMT variable.
	for _, q := range []pageQuery{first, next} {
		for name, p := range q.params {
			if seen[name] {
				continue
			}
			shared := base.params[name]
			if shared == nil || shared.Type != p.Type || shared.Nullable != p.Nullable {
				return invalid(fmt.Sprintf("parameter %q must be a cursor or match a reference filter", name))
			}
		}
	}
	return cursor, nil
}

// Earlier pages have already been proved equal on *every* database in scope.
// Thus the row at offset-1 is the candidate's actual last row. Restrict both
// sides to that binding, with SQL NULL-safe equality. If the previous page
// was short the boundary is absent, so there is no subsequent request.
func pageGuard(base ir.Query, cursor []pageCursor, offset int) ir.Query {
	var pred ir.Expr
	for _, c := range cursor {
		attr := base.OutputAttrs()[c.index]
		eq := &ir.BinaryExpr{
			Op: ir.BinNullSafeEq, Type: schema.TypeBool,
			Left:  &ir.ColRef{Index: c.index, Name: attr.Name, Type: attr.Type},
			Right: &ir.ParamRef{Name: c.param, Type: attr.Type, Nullable: true},
		}
		if pred == nil {
			pred = eq
		} else {
			pred = &ir.BinaryExpr{Op: ir.BinAnd, Left: pred, Right: eq, Type: schema.TypeBool}
		}
	}
	boundary := &ir.Filter{Input: pageSlice(base, offset-1, 1), Pred: pred}
	return &ir.Filter{Input: &ir.Values{Rows: [][]ir.Expr{{}}}, Pred: &ir.ExistsExpr{Subquery: boundary}}
}

func guardedPage(guard, page ir.Query) ir.Query {
	// The guard has zero columns and at most one row, preserving page order.
	// LATERAL also guards runtime errors on unreachable continuations.
	return &ir.Join{Type: ir.JoinCross, Lateral: true, Left: guard, Right: page, Attrs: page.OutputAttrs()}
}
