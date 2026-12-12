package smt

import (
	"context"
	"reflect"
	"slices"
	"time"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

// ProofScope describes a sufficient local obligation proved at one bound.
// Context names the unchanged ancestors, from the root down to the hole.
type ProofScope struct {
	Path        string         `json:"path"`
	Context     []string       `json:"context"`
	Semantics   string         `json:"semantics"`
	Bound       int            `json:"bound"`
	TableBounds map[string]int `json:"table_bounds,omitempty"`
}

// Only UNSAT is compositional. A predicate, projection or join can mask a
// genuine difference in its input. Never expose a local model as a witness.
func (eng *Engine) solveScoped(ctx context.Context, full encodingPlan) VerifyOutcome {
	local, scope := full.changedSubtree()
	if scope == nil {
		return eng.solvePlan(ctx, full)
	}
	if full.req.Timeout > 0 {
		// Both attempts share the caller's wall-clock deadline.
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, full.req.Timeout)
		defer cancel()
		local.req.Timeout = max(time.Nanosecond, full.req.Timeout/2)
	}
	out := eng.solvePlan(ctx, local)
	if out.Status == StatusUnsat {
		out.ProofScope = scope
		return out
	}
	fallback := eng.solvePlan(ctx, full)
	fallback.Elapsed += out.Elapsed
	return fallback
}

func (p encodingPlan) changedSubtree() (encodingPlan, *ProofScope) {
	if !p.closed || reflect.DeepEqual(p.req.Q1, p.req.Q2) {
		return encodingPlan{}, nil
	}
	req := p.req
	scope := &ProofScope{Path: "root", Semantics: "bag", Bound: req.Bound}
	for {
		a, b, op, edge, list := commonParent(req.Q1, req.Q2)
		if a == nil || b == nil || !slices.Equal(a.OutputAttrs(), b.OutputAttrs()) {
			break
		}
		req.UseListSemantics = req.UseListSemantics || list
		req.Q1, req.Q2 = a, b
		scope.Path += "." + edge
		scope.Context = append(scope.Context, op)
	}
	if len(scope.Context) == 0 {
		return encodingPlan{}, nil
	}
	// Strict value equality alone does not establish substitutability for
	// unknown types or for strings carrying implicit collation information.
	for _, a := range req.Q1.OutputAttrs() {
		switch a.Type {
		case schema.TypeInt, schema.TypeBool, schema.TypeFloat, schema.TypeDate, schema.TypeTimestamp:
		default:
			return encodingPlan{}, nil
		}
	}
	local, err := planEncoding(req)
	if err != nil || local.cost >= p.cost {
		return encodingPlan{}, nil
	}
	if req.UseListSemantics {
		scope.Semantics = "list"
	}
	scope.TableBounds = make(map[string]int)
	for _, table := range (&encoder{req: req}).collectNeededTables() {
		scope.TableBounds[table] = req.tableBound(table)
	}
	local.proofOnly = true
	return local, scope
}

// Decompose one matching context only. Compare complete typed operator shells
// and the unchanged sibling, not a pretty-printed or alias-erasing fingerprint.
// Sort is deliberately a barrier: equal bags (even active lists) need not
// preserve its tie-breaking when deleted slots occupy different positions.
func commonParent(a, b ir.Query) (left, right ir.Query, op, edge string, list bool) {
	switch x := a.(type) {
	case *ir.Filter:
		if y, ok := b.(*ir.Filter); ok && reflect.DeepEqual(x.Pred, y.Pred) {
			return x.Input, y.Input, "filter", "input", false
		}
	case *ir.Project:
		if y, ok := b.(*ir.Project); ok && x.Distinct == y.Distinct && slices.Equal(x.Attrs, y.Attrs) && reflect.DeepEqual(x.Items, y.Items) {
			return x.Input, y.Input, "project", "input", x.Distinct
		}
	case *ir.Rename:
		if y, ok := b.(*ir.Rename); ok && x.Alias == y.Alias && slices.Equal(x.Attrs, y.Attrs) {
			return x.Input, y.Input, "rename", "input", false
		}
	case *ir.Limit:
		if y, ok := b.(*ir.Limit); ok && x.CountExpr == nil && y.CountExpr == nil && x.OffsetExpr == nil && y.OffsetExpr == nil &&
			x.Offset == y.Offset && reflect.DeepEqual(x.Count, y.Count) {
			return x.Input, y.Input, "limit", "input", true
		}
	case *ir.Aggregate:
		if y, ok := b.(*ir.Aggregate); ok && x.Distinct == y.Distinct && slices.Equal(x.Attrs, y.Attrs) &&
			reflect.DeepEqual(x.Items, y.Items) && reflect.DeepEqual(x.GroupBy, y.GroupBy) && reflect.DeepEqual(x.Having, y.Having) {
			// Preserve the order of group representatives as well as multiplicity.
			return x.Input, y.Input, "aggregate", "input", true
		}
	case *ir.Join:
		if y, ok := b.(*ir.Join); ok && !x.Lateral && !y.Lateral && x.Type == y.Type &&
			slices.Equal(x.Attrs, y.Attrs) && reflect.DeepEqual(x.On, y.On) {
			if reflect.DeepEqual(x.Right, y.Right) {
				return x.Left, y.Left, "join", "left", false
			}
			if reflect.DeepEqual(x.Left, y.Left) {
				return x.Right, y.Right, "join", "right", false
			}
		}
	case *ir.SetOp:
		if y, ok := b.(*ir.SetOp); ok && x.Op == ir.SetUnionAll && x.Op == y.Op && slices.Equal(x.Attrs, y.Attrs) {
			if reflect.DeepEqual(x.Right, y.Right) {
				return x.Left, y.Left, "union_all", "left", false
			}
			if reflect.DeepEqual(x.Left, y.Left) {
				return x.Right, y.Right, "union_all", "right", false
			}
		}
	}
	return
}
