package smt

import (
	"strings"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

// uniqueRightKey recognizes conjunctions that constrain every column of an
// enforced key on a base scan. Ordinary equality excludes NULL matches, so
// nullable UNIQUE keys are safe; null-safe equality and coercions are not.
func uniqueRightKey(j *ir.Join, s *schema.Schema) bool {
	scan, ok := j.Right.(*ir.Scan)
	if !ok || j.Lateral || (j.Type != ir.JoinInner && j.Type != ir.JoinLeft) {
		return false
	}
	table, ok := s.TableByName(scan.Table)
	if !ok {
		return false
	}
	left := j.Left.OutputAttrs()
	covered := make(map[string]bool)
	var visit func(ir.Expr)
	visit = func(ex ir.Expr) {
		eq, ok := ex.(*ir.BinaryExpr)
		if !ok {
			return
		}
		if eq.Op == ir.BinAnd {
			visit(eq.Left)
			visit(eq.Right)
			return
		}
		a, aOK := eq.Left.(*ir.ColRef)
		b, bOK := eq.Right.(*ir.ColRef)
		if eq.Op != ir.BinEq || !aOK || !bOK || a.OuterDepth != 0 || b.OuterDepth != 0 {
			return
		}
		i, k := min(a.Index, b.Index), max(a.Index, b.Index)-len(left)
		if i < 0 || i >= len(left) || k < 0 || k >= len(table.Columns) {
			return
		}
		key := table.Columns[k]
		if left[i].Type == schema.TypeInt && key.Type == schema.TypeInt {
			covered[strings.ToLower(key.Name)] = true
		}
	}
	visit(j.On)
	for _, c := range s.Constraints {
		if (c.Kind != schema.ConstraintPrimaryKey && c.Kind != schema.ConstraintUnique) ||
			strings.ToLower(c.Table) != strings.ToLower(scan.Table) || len(c.Columns) == 0 {
			continue
		}
		all := true
		for _, key := range c.Columns {
			all = all && covered[strings.ToLower(key)]
		}
		if all {
			return true
		}
	}
	return false
}

// The key implies at most one true match per left row. Pick that row, or
// an arbitrary deleted row if none matched. Keep outer-join padding separate
// so the sequence of active rows (matches, then unmatched rows) is unchanged.
func (e *encoder) keyedRow(left SymTuple, right *SymRel, matches []Term) SymTuple {
	cols := make([]SymVal, len(left.Cols)+len(right.Attrs))
	copy(cols, left.Cols)
	tail := cols[len(left.Cols):]
	copy(tail, right.Rows[0].Cols)
	for i := 1; i < len(matches); i++ {
		for k, v := range right.Rows[i].Cols {
			prev := &tail[k]
			prev.Val = e.sc.Bind("keyv", Ite(matches[i], v.Val, prev.Val))
			prev.IsNull = e.sc.Bind("keyn", Ite(matches[i], v.IsNull, prev.IsNull))
			if prev.HasFixedScale {
				prev.ScaledInt = e.sc.Bind("keys", Ite(matches[i], v.ScaledInt, prev.ScaledInt))
			}
		}
	}
	return SymTuple{Del: e.sc.Bind("keydel", Not(Or(matches...))), Cols: cols}
}

// A projection of local column references can be applied as join rows are
// emitted. Only the ON expression needs the full input width.
func directProjection(p *ir.Project, j *ir.Join) []int {
	if j.Lateral || p.Distinct {
		return nil
	}
	indices := make([]int, len(p.Items))
	for i, it := range p.Items {
		c, ok := it.Expr.(*ir.ColRef)
		if !ok || c.OuterDepth != 0 || c.Index < 0 || c.Index >= len(j.Attrs) {
			return nil
		}
		indices[i] = c.Index
	}
	return indices
}
