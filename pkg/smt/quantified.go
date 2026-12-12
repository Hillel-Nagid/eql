package smt

import (
	"fmt"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

func (e *encoder) evalSubqueryComparison(n *ir.InSubqueryExpr, row SymTuple, eval func(ir.Expr) (SymVal, error)) (SymVal, error) {
	op := n.Op
	if op == "" {
		op = ir.BinEq
	}
	switch op {
	case ir.BinEq, ir.BinNeq, ir.BinLt, ir.BinLte, ir.BinGt, ir.BinGte, ir.BinNullSafeEq, ir.BinIsDistinctFrom:
	default:
		return SymVal{}, fmt.Errorf("invalid subquery comparison %q", op)
	}
	lhs := make([]SymVal, len(n.Exprs))
	for i, ex := range n.Exprs {
		v, err := eval(ex)
		if err != nil {
			return SymVal{}, err
		}
		lhs[i] = v
	}
	e.outerRows = append(e.outerRows, row)
	sub, err := e.evalQuery(n.Subquery)
	e.outerRows = e.outerRows[:len(e.outerRows)-1]
	if err != nil {
		return SymVal{}, err
	}
	if len(lhs) == 0 || len(lhs) != len(sub.Attrs) {
		return SymVal{}, fmt.Errorf("subquery comparison arity mismatch (%d vs %d)", len(lhs), len(sub.Attrs))
	}
	combine := func(op ir.BinaryOp, l, r SymVal) SymVal {
		return e.bindVal("cmp", e.applyBinary(op, l, r, schema.TypeBool))
	}
	if n.Single {
		// The frontend requires a provably at-most-one-row RHS. An empty
		// single-row subquery supplies a row of NULLs, not an empty set.
		rhs := makeNullCols(sub.Attrs)
		active := make([]Term, len(sub.Rows))
		for i, r := range sub.Rows {
			active[i] = Not(r.Del)
			rhs = e.iteVals(active[i], r.Cols, rhs)
		}
		e.trace.subqueries = append(e.trace.subqueries, e.members("SINGLE ROW", sub.Rows, active))
		return ir.CompareRows(op, lhs, rhs, combine), nil
	}

	// Deleted rows contribute the identity, including when the comparison
	// itself would yield UNKNOWN. This also gives ALL(empty) = TRUE.
	fold := ir.BinOr
	if n.All {
		fold = ir.BinAnd
	}
	identity := SymVal{IsNull: False, Val: BoolLit(n.All), Type: schema.TypeBool}
	acc := identity
	comparisons := make([]SymVal, len(sub.Rows))
	for i, r := range sub.Rows {
		cmp := ir.CompareRows(op, lhs, r.Cols, combine)
		comparisons[i] = iteSymVal(r.Del, identity, cmp)
		acc = combine(fold, acc, comparisons[i])
	}
	// Keep exactly the witnesses to the folded truth value. In particular
	// UNKNOWN rows do not explain IN when another row was a TRUE match.
	witnesses := make([]Term, len(comparisons))
	for i, cmp := range comparisons {
		witnesses[i] = And(Not(sub.Rows[i].Del), e.symValNullSafeEq(acc, cmp))
	}
	label := "IN"
	if n.All {
		label = "ALL"
	} else if op != ir.BinEq {
		label = "ANY"
	}
	if n.Not {
		label = "NOT " + label
		acc = e.applyUnary(ir.UnaryNot, acc, schema.TypeBool)
	}
	e.trace.subqueries = append(e.trace.subqueries, e.members(label, sub.Rows, witnesses))
	return acc, nil
}
