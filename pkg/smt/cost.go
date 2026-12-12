package smt

import (
	"fmt"
	"math"
	"strings"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

// DefaultMaxEncodingCost limits symbolic work, not solver time or script bytes.
const DefaultMaxEncodingCost int64 = 1_000_000

// ValidateTableBounds checks caps even for tables outside the current query.
func ValidateTableBounds(s *schema.Schema, bounds map[string]int) error {
	if s == nil && len(bounds) != 0 {
		return fmt.Errorf("table bounds require a schema")
	}
	seen := make(map[string]bool, len(bounds))
	for name, bound := range bounds {
		if _, ok := s.TableByName(name); !ok {
			return fmt.Errorf("unknown table %q in table bounds", name)
		}
		if bound < 0 {
			return fmt.Errorf("negative table bound for %q", name)
		}
		key := strings.ToLower(name)
		if seen[key] {
			return fmt.Errorf("duplicate table bound for %q", name)
		}
		seen[key] = true
	}
	return nil
}

func (req VerifyRequest) tableBound(name string) int {
	for table, cap := range req.TableBounds {
		if strings.ToLower(table) == strings.ToLower(name) {
			return min(req.Bound, cap)
		}
	}
	return req.Bound
}

// Array parameters use their own bounds, independently of table cardinality.
func (req VerifyRequest) arraySlots(name string) int64 {
	if req.Parameters != nil {
		if p, ok := req.Parameters.Inputs[strings.ToLower(name)]; ok && p.MaxLength != nil {
			return int64(max(0, *p.MaxLength))
		}
	}
	if req.ArrayBound > 0 {
		return int64(req.ArrayBound)
	}
	return DefaultArrayBound
}

// EstimateEncodingCost estimates the whole-query fallback before allocating any
// symbolic relations. Count candidate slots (including DEL slots), not expected
// result rows: a WHERE false, DISTINCT or LIMIT does not shrink the encoding.
// Saturate rather than wrapping for many-way joins and correlated subqueries.
func EstimateEncodingCost(req VerifyRequest) (int64, error) {
	p, err := planEncoding(req)
	return p.cost, err
}

type encodingPlan struct {
	req  VerifyRequest
	cost int64
	ctes map[string]int64
	// Only closed plans with deterministic operations can be lifted.
	closed    bool
	proofOnly bool
	hasSort   bool
	keyJoins  map[*ir.Join]bool
}

func product(a, b int64) int64 {
	if a != 0 && b > math.MaxInt64/a {
		return math.MaxInt64
	}
	return a * b
}

func sum(a, b int64) int64 {
	return a + min(b, math.MaxInt64-a)
}

func (p *encodingPlan) charge(units ...int64) {
	n := int64(1)
	for _, u := range units {
		n = product(n, u)
	}
	p.cost = sum(p.cost, n)
}

func planEncoding(req VerifyRequest) (encodingPlan, error) {
	p := encodingPlan{req: req, closed: !req.CheckOverflow && len(req.ExcludedModels) == 0,
		ctes: make(map[string]int64)}
	if req.Q1 == nil || req.Q2 == nil {
		return p, fmt.Errorf("two queries are required")
	}
	if req.Bound < 0 || req.MaxEncodingCost < 0 {
		return p, fmt.Errorf("bound and max encoding cost must be non-negative")
	}
	if err := ValidateTableBounds(req.Schema, req.TableBounds); err != nil {
		return p, err
	}
	if req.Schema == nil {
		p.req.Schema = &schema.Schema{}
	}
	if req.Parameters != nil {
		for name, input := range req.Parameters.Inputs {
			p.charge(1)
			if input.IsArray {
				p.charge(req.arraySlots(name))
			}
		}
		for _, pred := range req.Parameters.Predicates {
			p.expr(pred, 1, 1)
		}
	}
	needed := (&encoder{req: p.req}).collectNeededTables()
	rows := make(map[string]int64, len(needed))
	for _, name := range needed {
		t, ok := p.req.Schema.TableByName(name)
		if !ok {
			return p, fmt.Errorf("missing table %q in schema", name)
		}
		rows[name] = int64(req.tableBound(name))
		p.charge(rows[name], 1+int64(len(t.Columns)), 1+int64(len(req.ExcludedModels)))
	}
	for _, c := range p.req.Schema.Constraints {
		n := rows[strings.ToLower(c.Table)]
		width := int64(max(1, len(c.Columns)))
		switch c.Kind {
		case schema.ConstraintUnique, schema.ConstraintPrimaryKey:
			p.charge(n, n, width)
		case schema.ConstraintForeignKey:
			p.charge(n, rows[strings.ToLower(c.RefTable)], width)
		case schema.ConstraintCheck, schema.ConstraintAutoInc:
			p.charge(n)
		}
	}
	baseCost := p.cost
	p.keyJoins = make(map[*ir.Join]bool)
	a := p.query(req.Q1, 1)
	b := p.query(req.Q2, 1)
	// Removing DEL slots is not transparent to tie-breaking in the sorting
	// network, scope-dependent expressions, or query-specific error guards.
	if len(p.keyJoins) > 0 && (!p.closed || p.hasSort) {
		p.keyJoins = nil
		p.cost = baseCost
		a = p.query(req.Q1, 1)
		b = p.query(req.Q2, 1)
	}
	width := int64(max(len(req.Q1.OutputAttrs()), len(req.Q2.OutputAttrs()))) + 1
	p.charge(sum(a, b), width) // model outputs
	if req.UseListSemantics {
		p.charge(a, b, width)
	} else {
		p.charge(sum(a, b), sum(a, b), width)
	}
	return p, nil
}

// query returns the number of symbolic rows per invocation. calls accounts for
// LATERAL and nested subqueries; CTE scans reuse the rows of their definition.
func (p *encodingPlan) query(q ir.Query, calls int64) int64 {
	p.charge(calls)
	width := int64(len(q.OutputAttrs())) + 1
	var rows int64
	switch n := q.(type) {
	case *ir.Scan:
		if count, ok := p.ctes[n.Table]; ok {
			return count
		}
		return int64(p.req.tableBound(n.Table))
	case *ir.ArrayScan:
		// UNNEST zips inputs with NULL padding, not a Cartesian product.
		p.closed = false
		n.WalkInputs(func(x ir.Expr) { p.expr(x, calls, 1) })
		for _, input := range n.Inputs {
			if input.Param != nil {
				rows = max(rows, p.req.arraySlots(input.Param.Name))
			} else {
				rows = max(rows, int64(len(input.Elements)))
			}
		}
	case *ir.Values:
		rows = int64(len(n.Rows))
		for _, row := range n.Rows {
			for _, ex := range row {
				p.expr(ex, calls, 1)
			}
		}
	case *ir.Rename:
		return p.query(n.Input, calls)
	case *ir.With:
		p.closed = false
		saved := p.ctes
		p.ctes = make(map[string]int64)
		for k, v := range saved {
			p.ctes[k] = v
		}
		for _, cte := range n.CTEs {
			p.ctes[cte.Name] = p.query(cte.Query, calls)
		}
		rows = p.query(n.Main, calls)
		p.ctes = saved
		return rows
	case *ir.Filter:
		rows = p.query(n.Input, calls)
		p.expr(n.Pred, product(rows, calls), rows)
	case *ir.Project:
		rows = p.query(n.Input, calls)
		for _, it := range n.Items {
			p.expr(it.Expr, product(rows, calls), rows)
		}
		if n.Distinct {
			p.charge(rows, rows, calls, width)
		}
	case *ir.Join:
		a := p.query(n.Left, calls)
		rightCalls := calls
		if n.Lateral {
			p.closed = false
			rightCalls = product(calls, a)
		}
		b := p.query(n.Right, rightCalls)
		rows = product(a, b)
		p.expr(n.On, product(rows, calls), rows)
		p.charge(rows, calls, width)
		if p.keyJoins != nil && b > 1 && uniqueRightKey(n, p.req.Schema) {
			p.keyJoins[n] = true
			rows = a
		}
		if n.Type == ir.JoinLeft || n.Type == ir.JoinFull {
			rows = sum(rows, a)
		}
		if n.Type == ir.JoinRight || n.Type == ir.JoinFull {
			rows = sum(rows, b)
		}
	case *ir.SetOp:
		a, b := p.query(n.Left, calls), p.query(n.Right, calls)
		rows = sum(a, b)
		if n.Op != ir.SetUnionAll {
			p.charge(rows, rows, calls, width)
		}
		if n.Op != ir.SetUnion && n.Op != ir.SetUnionAll {
			rows = a
		}
	case *ir.Aggregate:
		count := p.query(n.Input, calls)
		rows = 1
		if len(n.GroupBy) != 0 {
			rows = count
			for _, g := range n.GroupBy {
				p.expr(g, product(count, calls), count)
			}
			p.charge(count, count, calls, int64(len(n.GroupBy)))
		}
		for _, it := range n.Items {
			p.expr(it.Expr, product(rows, calls), count)
		}
		p.expr(n.Having, product(rows, calls), count)
		if n.Distinct {
			p.charge(rows, rows, calls, width)
		}
	case *ir.Sort:
		p.hasSort = true
		rows = p.query(n.Input, calls)
		for _, key := range n.Keys {
			p.expr(key.Expr, product(rows, calls), rows)
		}
		p.charge(rows, rows, calls, width+int64(len(n.Keys)))
	case *ir.Limit:
		rows = p.query(n.Input, calls)
		p.expr(n.CountExpr, calls, 1)
		p.expr(n.OffsetExpr, calls, 1)
	default:
		p.closed = false
		p.cost = math.MaxInt64
	}
	p.charge(rows, calls, width)
	return rows
}

func (p *encodingPlan) expr(ex ir.Expr, calls, groupSize int64) {
	if ex == nil {
		return
	}
	p.charge(calls)
	// Literal interning order and mixed collations are not invariant under
	// extraction. Keep such queries in their original encoding context.
	if ex.ExprType() == schema.TypeString || ex.ExprType() == schema.TypeUnknown {
		p.closed = false
	}
	child := func(x ir.Expr) { p.expr(x, calls, groupSize) }
	switch n := ex.(type) {
	case *ir.ColRef:
		if n.OuterDepth != 0 {
			p.closed = false
		}
	case *ir.Literal:
	case *ir.ParamRef:
		p.closed = false
	case *ir.CastExpr:
		child(n.Arg)
		p.scaleCost(n.Scale, calls)
	case *ir.RoundExpr:
		child(n.Arg)
		p.scaleCost(n.Scale, calls)
	case *ir.UnaryExpr:
		child(n.Arg)
	case *ir.BinaryExpr:
		if n.Op == ir.BinDiv || n.Op == ir.BinIntDiv || n.Op == ir.BinMod {
			// Runtime errors are observable in evaluation order.
			p.closed = false
		}
		child(n.Left)
		child(n.Right)
	case *ir.NullIfExpr:
		child(n.Left)
		child(n.Right)
	case *ir.CaseExpr:
		for _, w := range n.Whens {
			child(w.Cond)
			child(w.Result)
		}
		child(n.Else)
	case *ir.CoalesceExpr:
		for _, a := range n.Args {
			child(a)
		}
	case *ir.FuncExpr:
		p.closed = false
		for _, a := range n.Args {
			child(a)
		}
	case *ir.InListExpr:
		child(n.Expr)
		for _, a := range n.List {
			child(a)
		}
	case *ir.ArrayAnyExpr:
		p.closed = false
		child(n.Elem)
		p.charge(calls, p.req.arraySlots(n.ArrayParam))
	case *ir.ArrayCardinalityExpr:
		p.closed = false
		p.charge(calls, p.req.arraySlots(n.ArrayParam))
	case *ir.InSubqueryExpr:
		p.closed = false
		for _, a := range n.Exprs {
			child(a)
		}
		p.charge(calls, p.query(n.Subquery, calls), 1+int64(len(n.Exprs)))
	case *ir.ExistsExpr:
		p.closed = false
		p.charge(calls, p.query(n.Subquery, calls))
	case *ir.ScalarSubqueryExpr:
		p.closed = false
		p.charge(calls, p.query(n.Subquery, calls))
	case *ir.AggExpr:
		p.charge(calls, groupSize)
		p.expr(n.Filter, product(calls, groupSize), groupSize)
		if ir.IsCollection(n.Type) {
			p.closed = false
			p.charge(calls, groupSize, groupSize, int64(1+len(n.OrderBy)))
			for _, key := range n.OrderBy {
				p.expr(key.Expr, product(calls, groupSize), groupSize)
			}
		}
		if n.Distinct {
			p.charge(calls, groupSize, groupSize)
		}
		p.expr(n.Arg, product(calls, groupSize), groupSize)
	case *ir.WindowExpr:
		p.closed = false
		child(n.Default)
		p.charge(calls, groupSize, int64(1+len(n.PartitionBy)+len(n.OrderBy)))
		if n.Func == ir.WinDenseRank || n.Distinct || ir.IsCollection(n.Type) {
			p.charge(calls, groupSize, groupSize)
		}
		for _, k := range n.PartitionBy {
			child(k)
		}
		for _, k := range n.OrderBy {
			child(k.Expr)
		}
		p.expr(n.Arg, product(calls, groupSize), groupSize)
	default:
		p.closed = false
		p.cost = math.MaxInt64
	}
}

func (p *encodingPlan) scaleCost(scale int, calls int64) {
	if scale == math.MinInt {
		p.cost = math.MaxInt64
		return
	}
	p.charge(calls, int64(max(scale, -scale)))
}
