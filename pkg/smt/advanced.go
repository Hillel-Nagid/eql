package smt

import (
	"encoding/json"
	"fmt"
	"math/big"
	"strings"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

// ExcludedDB represents a concrete base-database model rejected by live DB validation
// (used as a CEGAR blocking clause on subsequent Z3 iterations).
type ExcludedDB struct {
	Tables []CounterexampleTable
}

// evalProjectWithWindows evaluates a Project operator whose items may contain WindowExprs.
func (e *encoder) evalProjectWithWindows(proj *ir.Project, in *SymRel) (*SymRel, error) {
	n := len(in.Rows)
	// Precompute every distinct WindowExpr once over all rows in O(N^2).
	winCache := make(map[*ir.WindowExpr][]SymVal)
	var precompute func(ex ir.Expr) error
	precompute = func(ex ir.Expr) error {
		if ex == nil {
			return nil
		}
		switch node := ex.(type) {
		case *ir.WindowExpr:
			if _, ok := winCache[node]; ok {
				return nil
			}
			vals, err := e.evalWindowExprAll(node, in.Rows)
			if err != nil {
				return err
			}
			winCache[node] = vals
		case *ir.UnaryExpr:
			return precompute(node.Arg)
		case *ir.BinaryExpr:
			if err := precompute(node.Left); err != nil {
				return err
			}
			return precompute(node.Right)
		case *ir.CaseExpr:
			for _, w := range node.Whens {
				if err := precompute(w.Cond); err != nil {
					return err
				}
				if err := precompute(w.Result); err != nil {
					return err
				}
			}
			return precompute(node.Else)
		case *ir.CoalesceExpr:
			for _, a := range node.Args {
				if err := precompute(a); err != nil {
					return err
				}
			}
		case *ir.NullIfExpr:
			if err := precompute(node.Left); err != nil {
				return err
			}
			return precompute(node.Right)
		case *ir.CastExpr:
			return precompute(node.Arg)
		case *ir.RoundExpr:
			return precompute(node.Arg)
		case *ir.FuncExpr:
			for _, a := range node.Args {
				if err := precompute(a); err != nil {
					return err
				}
			}
		case *ir.ArrayAnyExpr:
			return precompute(node.Elem)
		}
		return nil
	}
	for _, it := range proj.Items {
		if err := precompute(it.Expr); err != nil {
			return nil, err
		}
	}

	rows := make([]SymTuple, n)
	for i, r := range in.Rows {
		e.activeRowDel = r.Del
		cols := make([]SymVal, len(proj.Items))
		for j, it := range proj.Items {
			v, err := e.evalExprWithWindowCache(it.Expr, r, i, winCache)
			if err != nil {
				return nil, err
			}
			cols[j] = e.bindVal("p", v)
		}
		rows[i] = SymTuple{Del: r.Del, Cols: cols}
	}
	e.activeRowDel = False
	rel := &SymRel{Attrs: proj.Attrs, Rows: rows}
	if proj.Distinct {
		rel = e.deduplicate(rel)
	}
	return rel, nil
}

func (e *encoder) evalExprWithWindowCache(ex ir.Expr, row SymTuple, rowIdx int, cache map[*ir.WindowExpr][]SymVal) (SymVal, error) {
	switch n := ex.(type) {
	case *ir.WindowExpr:
		if vals, ok := cache[n]; ok && rowIdx < len(vals) {
			return vals[rowIdx], nil
		}
		return SymVal{}, fmt.Errorf("window expression not precomputed")
	case *ir.UnaryExpr:
		a, err := e.evalExprWithWindowCache(n.Arg, row, rowIdx, cache)
		if err != nil {
			return SymVal{}, err
		}
		return e.applyUnary(n.Op, a, n.Type), nil
	case *ir.BinaryExpr:
		l, err := e.evalExprWithWindowCache(n.Left, row, rowIdx, cache)
		if err != nil {
			return SymVal{}, err
		}
		r, err := e.evalExprWithWindowCache(n.Right, row, rowIdx, cache)
		if err != nil {
			return SymVal{}, err
		}
		return e.applyBinary(n.Op, l, r, n.Type), nil
	case *ir.CaseExpr:
		var res SymVal
		if n.Else != nil {
			var err error
			res, err = e.evalExprWithWindowCache(n.Else, row, rowIdx, cache)
			if err != nil {
				return SymVal{}, err
			}
			res = e.coerceType(res, n.Type)
		} else {
			res = nullValOfType(n.Type)
		}
		for i := len(n.Whens) - 1; i >= 0; i-- {
			c, err := e.evalExprWithWindowCache(n.Whens[i].Cond, row, rowIdx, cache)
			if err != nil {
				return SymVal{}, err
			}
			v, err := e.evalExprWithWindowCache(n.Whens[i].Result, row, rowIdx, cache)
			if err != nil {
				return SymVal{}, err
			}
			v = e.coerceType(v, n.Type)
			condTrue := And(Not(c.IsNull), toBoolTerm(c.Val))
			res = iteSymVal(condTrue, v, res)
		}
		return res, nil
	case *ir.CoalesceExpr:
		res := nullValOfType(n.Type)
		for i := len(n.Args) - 1; i >= 0; i-- {
			v, err := e.evalExprWithWindowCache(n.Args[i], row, rowIdx, cache)
			if err != nil {
				return SymVal{}, err
			}
			v = e.coerceType(v, n.Type)
			res = iteSymVal(Not(v.IsNull), v, res)
		}
		return res, nil
	case *ir.NullIfExpr:
		l, err := e.evalExprWithWindowCache(n.Left, row, rowIdx, cache)
		if err != nil {
			return SymVal{}, err
		}
		r, err := e.evalExprWithWindowCache(n.Right, row, rowIdx, cache)
		if err != nil {
			return SymVal{}, err
		}
		eq := And(Not(l.IsNull), Not(r.IsNull), e.symValEqVal(l, r))
		return iteSymVal(eq, nullValOfType(l.Type), l), nil
	case *ir.CastExpr:
		a, err := e.evalExprWithWindowCache(n.Arg, row, rowIdx, cache)
		if err != nil {
			return SymVal{}, err
		}
		return e.applyCast(n, a), nil
	case *ir.RoundExpr:
		a, err := e.evalExprWithWindowCache(n.Arg, row, rowIdx, cache)
		if err != nil {
			return SymVal{}, err
		}
		return e.applyRound(a, n.Scale), nil
	case *ir.FuncExpr:
		args := make([]SymVal, len(n.Args))
		for i, a := range n.Args {
			v, err := e.evalExprWithWindowCache(a, row, rowIdx, cache)
			if err != nil {
				return SymVal{}, err
			}
			args[i] = v
		}
		return e.applyFuncExprVals(n, args), nil
	default:
		return e.evalExpr(ex, row)
	}
}

// evalWindowExprAll computes one WindowExpr across all N rows in O(N^2) quantifier-free SMT.
func (e *encoder) evalWindowExprAll(w *ir.WindowExpr, rows []SymTuple) ([]SymVal, error) {
	n := len(rows)
	out := make([]SymVal, n)
	if n == 0 {
		return out, nil
	}

	// 1. Evaluate PARTITION BY keys per row.
	partKeys := make([][]SymVal, n)
	for i, r := range rows {
		pks := make([]SymVal, len(w.PartitionBy))
		for k, pe := range w.PartitionBy {
			v, err := e.evalExpr(pe, r)
			if err != nil {
				return nil, err
			}
			pks[k] = e.bindVal("wpk", v)
		}
		partKeys[i] = pks
	}

	samePart := make([][]Term, n)
	for i := 0; i < n; i++ {
		samePart[i] = make([]Term, n)
		samePart[i][i] = True
	}
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			if len(w.PartitionBy) == 0 {
				samePart[i][j] = True
				samePart[j][i] = True
				continue
			}
			eqs := make([]Term, len(w.PartitionBy))
			for k := range w.PartitionBy {
				eqs[k] = e.symValNullSafeEq(partKeys[i][k], partKeys[j][k])
			}
			sp := e.sc.Bind("wsp", And(eqs...))
			samePart[i][j] = sp
			samePart[j][i] = sp
		}
	}

	// 2. Evaluate ORDER BY keys per row & pairwise strict-precedence / equality matrices.
	ordKeys := make([][]SymVal, n)
	for i, r := range rows {
		oks := make([]SymVal, len(w.OrderBy))
		for k, okSpec := range w.OrderBy {
			v, err := e.evalExpr(okSpec.Expr, r)
			if err != nil {
				return nil, err
			}
			oks[k] = e.bindVal("wok", v)
		}
		ordKeys[i] = oks
	}

	// ltOrd[a][b] = true iff active row a strictly precedes active row b under w.OrderBy.
	// eqOrd[a][b] = true iff rows a and b have identical w.OrderBy key tuples (NULL-safe).
	ltOrd := make([][]Term, n)
	eqOrd := make([][]Term, n)
	for i := 0; i < n; i++ {
		ltOrd[i] = make([]Term, n)
		eqOrd[i] = make([]Term, n)
		for j := 0; j < n; j++ {
			if i == j {
				ltOrd[i][j] = False
				eqOrd[i][j] = True
				continue
			}
			if len(w.OrderBy) == 0 {
				ltOrd[i][j] = False
				eqOrd[i][j] = True
				continue
			}
			ltOrd[i][j] = e.sc.Bind("wlt", e.keysStrictlyBefore(ordKeys[i], ordKeys[j], w.OrderBy))
			eqs := make([]Term, len(w.OrderBy))
			for k := range w.OrderBy {
				eqs[k] = e.symValNullSafeEq(ordKeys[i][k], ordKeys[j][k])
			}
			eqOrd[i][j] = e.sc.Bind("weq", And(eqs...))
		}
	}

	// 0-based position of row i within its partition (ordered by w.OrderBy, deterministic tie-break by slot j < i).
	posInPart := make([]Term, n)
	for i := 0; i < n; i++ {
		terms := make([]Term, 0, n)
		for j := 0; j < n; j++ {
			if i == j {
				continue
			}
			var before Term
			if j < i {
				before = Or(ltOrd[j][i], eqOrd[j][i])
			} else {
				before = ltOrd[j][i]
			}
			cond := And(Not(rows[j].Del), samePart[i][j], before)
			terms = append(terms, Ite(cond, One, Zero))
		}
		posInPart[i] = e.sc.Bind("wpos", Add(terms...))
	}

	switch w.Func {
	case ir.WinRowNumber:
		for i := 0; i < n; i++ {
			out[i] = SymVal{IsNull: False, Val: e.sc.Bind("rn", Add(posInPart[i], One)), Type: schema.TypeInt}
		}
		return out, nil

	case ir.WinRank:
		for i := 0; i < n; i++ {
			terms := make([]Term, 0, n)
			for j := 0; j < n; j++ {
				if i == j {
					continue
				}
				cond := And(Not(rows[j].Del), samePart[i][j], ltOrd[j][i])
				terms = append(terms, Ite(cond, One, Zero))
			}
			out[i] = SymVal{IsNull: False, Val: e.sc.Bind("rk", Add(One, Add(terms...))), Type: schema.TypeInt}
		}
		return out, nil

	case ir.WinDenseRank:
		for i := 0; i < n; i++ {
			terms := make([]Term, 0, n)
			for j := 0; j < n; j++ {
				if i == j {
					continue
				}
				// Count j only if j is active, in same partition, strictly precedes i,
				// AND no earlier active row k < j in the same partition has the same ORDER BY key as j.
				var dupEarlier []Term
				for k := 0; k < j; k++ {
					dupEarlier = append(dupEarlier, And(Not(rows[k].Del), samePart[i][k], eqOrd[k][j]))
				}
				cond := And(Not(rows[j].Del), samePart[i][j], ltOrd[j][i], Not(Or(dupEarlier...)))
				terms = append(terms, Ite(cond, One, Zero))
			}
			out[i] = SymVal{IsNull: False, Val: e.sc.Bind("drk", Add(One, Add(terms...))), Type: schema.TypeInt}
		}
		return out, nil

	case ir.WinCount, ir.WinSum, ir.WinAvg, ir.WinMin, ir.WinMax:
		// Build equivalent AggExpr and invoke evalAggFunc over each row's window frame!
		var af ir.AggFunc
		switch w.Func {
		case ir.WinCount:
			af = ir.AggCount
		case ir.WinSum:
			af = ir.AggSum
		case ir.WinAvg:
			af = ir.AggAvg
		case ir.WinMin:
			af = ir.AggMin
		case ir.WinMax:
			af = ir.AggMax
		}
		aggExpr := &ir.AggExpr{
			Func:     af,
			Arg:      w.Arg,
			Star:     w.Star,
			Distinct: w.Distinct,
			Type:     w.Type,
		}

		// Determine effective SQL frame.
		frame := w.Frame
		if frame == nil {
			if len(w.OrderBy) == 0 {
				frame = &ir.WindowFrame{
					Mode:  ir.FrameRows,
					Start: ir.WindowBound{Kind: ir.BoundUnboundedPreceding},
					End:   ir.WindowBound{Kind: ir.BoundUnboundedFollowing},
				}
			} else {
				// SQL standard default when ORDER BY is present: RANGE BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW.
				frame = &ir.WindowFrame{
					Mode:  ir.FrameRange,
					Start: ir.WindowBound{Kind: ir.BoundUnboundedPreceding},
					End:   ir.WindowBound{Kind: ir.BoundCurrentRow},
				}
			}
		}

		for i := 0; i < n; i++ {
			inFrame := make([]Term, n)
			for j := 0; j < n; j++ {
				inPart := And(Not(rows[j].Del), samePart[i][j])
				if frame.Mode == ir.FrameRange {
					loOK := True
					switch frame.Start.Kind {
					case ir.BoundUnboundedPreceding:
						loOK = True
					case ir.BoundCurrentRow:
						loOK = Not(ltOrd[j][i]) // j >= i in order
					}
					hiOK := True
					switch frame.End.Kind {
					case ir.BoundUnboundedFollowing:
						hiOK = True
					case ir.BoundCurrentRow:
						hiOK = Or(ltOrd[j][i], eqOrd[j][i]) // j <= i in order (includes peers!)
					}
					inFrame[j] = e.sc.Bind("wfr", And(inPart, loOK, hiOK))
				} else {
					// ROWS frame using posInPart[j] vs posInPart[i].
					loOK := True
					switch frame.Start.Kind {
					case ir.BoundUnboundedPreceding:
						loOK = True
					case ir.BoundPreceding:
						loOK = Gte(posInPart[j], Sub(posInPart[i], IntLit(frame.Start.Offset)))
					case ir.BoundCurrentRow:
						loOK = Gte(posInPart[j], posInPart[i])
					case ir.BoundFollowing:
						loOK = Gte(posInPart[j], Add(posInPart[i], IntLit(frame.Start.Offset)))
					}
					hiOK := True
					switch frame.End.Kind {
					case ir.BoundUnboundedFollowing:
						hiOK = True
					case ir.BoundPreceding:
						hiOK = Lte(posInPart[j], Sub(posInPart[i], IntLit(frame.End.Offset)))
					case ir.BoundCurrentRow:
						hiOK = Lte(posInPart[j], posInPart[i])
					case ir.BoundFollowing:
						hiOK = Lte(posInPart[j], Add(posInPart[i], IntLit(frame.End.Offset)))
					}
					inFrame[j] = e.sc.Bind("wfr", And(inPart, loOK, hiOK))
				}
			}
			v, err := e.evalAggFunc(aggExpr, rows, inFrame)
			if err != nil {
				return nil, err
			}
			out[i] = e.bindVal("wv", v)
		}
		return out, nil
	}

	return nil, fmt.Errorf("unsupported window function %s", w.Func)
}

func (e *encoder) keysStrictlyBefore(keysA, keysB []SymVal, spec []ir.OrderKey) Term {
	lexLt := False
	for k := len(spec) - 1; k >= 0; k-- {
		a, b := keysA[k], keysB[k]
		var aLtB Term
		if spec[k].Desc {
			aLtB = Gt(a.Val, b.Val)
		} else {
			aLtB = Lt(a.Val, b.Val)
		}
		bothNonNull := And(Not(a.IsNull), Not(b.IsNull))
		bothNull := And(a.IsNull, b.IsNull)
		var nullOrder Term
		if spec[k].NullsFirst {
			nullOrder = And(a.IsNull, Not(b.IsNull))
		} else {
			nullOrder = And(Not(a.IsNull), b.IsNull)
		}
		strictLt := Or(nullOrder, And(bothNonNull, aLtB))
		equal := Or(bothNull, And(bothNonNull, Eq(a.Val, b.Val)))
		lexLt = Or(strictLt, And(equal, lexLt))
	}
	return lexLt
}

// evalLateralJoin evaluates `L [CROSS|INNER|LEFT] JOIN LATERAL R [ON pred]` by
// symbolically evaluating R parameterized by each left row L[i] at OuterDepth=1.
func (e *encoder) evalLateralJoin(j *ir.Join, left *SymRel) (*SymRel, error) {
	nullRightCols := makeNullCols(j.Right.OutputAttrs())
	var rows []SymTuple

	for i := 0; i < len(left.Rows); i++ {
		e.outerRows = append(e.outerRows, left.Rows[i])
		rightI, err := e.evalQuery(j.Right)
		e.outerRows = e.outerRows[:len(e.outerRows)-1]
		if err != nil {
			return nil, err
		}

		matchesI := make([]Term, len(rightI.Rows))
		for k := 0; k < len(rightI.Rows); k++ {
			combined := make([]SymVal, 0, len(left.Rows[i].Cols)+len(rightI.Rows[k].Cols))
			combined = append(combined, left.Rows[i].Cols...)
			combined = append(combined, rightI.Rows[k].Cols...)
			bothActive := And(Not(left.Rows[i].Del), Not(rightI.Rows[k].Del))

			onTrue := True
			if j.On != nil {
				e.activeRowDel = Not(bothActive)
				pv, err := e.evalExpr(j.On, SymTuple{Del: Not(bothActive), Cols: combined})
				e.activeRowDel = False
				if err != nil {
					return nil, err
				}
				onTrue = And(Not(pv.IsNull), toBoolTerm(pv.Val))
			}
			m := e.sc.Bind("ljm", And(bothActive, onTrue))
			matchesI[k] = m
			rows = append(rows, SymTuple{Del: Not(m), Cols: combined})
		}

		if j.Type == ir.JoinLeft {
			anyMatch := Or(matchesI...)
			padDel := e.sc.Bind("lljd", Or(left.Rows[i].Del, anyMatch))
			combined := make([]SymVal, 0, len(left.Rows[i].Cols)+len(nullRightCols))
			combined = append(combined, left.Rows[i].Cols...)
			combined = append(combined, nullRightCols...)
			rows = append(rows, SymTuple{Del: padDel, Cols: combined})
		}
	}

	return &SymRel{Attrs: j.Attrs, Rows: rows}, nil
}

// applyNumericColumnBounds enforces exact SQL integer bit-width ranges (INT2/INT4/INT8)
// and fixed-scale NUMERIC(p, s) grid constraints on base table columns when StrictNumeric or CheckOverflow is enabled.
func (e *encoder) applyNumericColumnBounds(tblName string, rowIdx int, c schema.Column, del, isNull Term, col *SymVal) {
	if !e.req.StrictNumeric && !e.req.CheckOverflow {
		return
	}
	activeNonNull := And(Not(del), Not(isNull))
	if c.Type == schema.TypeInt && c.BitWidth > 0 {
		minT, maxT, ok := intBitWidthBounds(c.BitWidth)
		if ok {
			e.sc.Assert(Implies(activeNonNull, And(Gte(col.Val, minT), Lte(col.Val, maxT))))
		}
	}
	if e.req.StrictNumeric && c.Type == schema.TypeFloat && c.Precision > 0 && c.Precision <= 100 && c.Scale >= 0 && c.Scale <= c.Precision {
		// Constrain NUMERIC(p, s) to exact base-10 multiples of 10^-s in [-(10^p - 1), 10^p - 1]
		// using arbitrary-precision big.Int literals (handles NUMERIC(19,4), NUMERIC(36,18), etc.).
		scaled := e.sc.DeclareConst(fmt.Sprintf("dec_%s_%d_%s", sanitizeSMT(tblName), rowIdx, sanitizeSMT(c.Name)), SortInt)
		maxScaled := new(big.Int).Sub(Pow10BigInt(c.Precision), big.NewInt(1))
		negMaxScaled := new(big.Int).Neg(maxScaled)
		e.sc.Assert(Implies(activeNonNull, And(Gte(scaled, BigIntLit(negMaxScaled)), Lte(scaled, BigIntLit(maxScaled)))))
		e.sc.Assert(Implies(Or(del, isNull), Eq(scaled, Zero)))
		if c.Scale == 0 {
			e.sc.Assert(Implies(activeNonNull, Eq(col.Val, ToReal(scaled))))
		} else {
			e.sc.Assert(Implies(activeNonNull, Eq(Mul(col.Val, Pow10RealTerm(c.Scale)), ToReal(scaled))))
		}
		col.HasFixedScale = true
		col.ScaledInt = scaled
	}
}

// recordIntOverflow checks whether an integer arithmetic result exceeds its SQL bit-width
// on an active row, appending the condition to the current query's overflow slice.
func (e *encoder) recordIntOverflow(res SymVal) {
	if !e.req.CheckOverflow || res.Type != schema.TypeInt || res.BitWidth <= 0 || res.Val.Sort != SortInt {
		return
	}
	minT, maxT, ok := intBitWidthBounds(res.BitWidth)
	if !ok {
		return
	}
	ov := e.sc.Bind("ovf", And(Not(e.activeRowDel), Not(res.IsNull), Or(Lt(res.Val, minT), Gt(res.Val, maxT))))
	if e.curQuery == 1 {
		e.q1Overflows = append(e.q1Overflows, ov)
	} else if e.curQuery == 2 {
		e.q2Overflows = append(e.q2Overflows, ov)
	}
}

// applyRound implements SQL half-away-from-zero rounding: ROUND(x, scale).
// Uses exact no-op and pure-LIA scaled-integer rounding whenever the input has a known fixed scale,
// and falls back to linear floor inequalities for arbitrary reals (e.g. AVG).
func (e *encoder) applyRound(a SymVal, scale int) SymVal {
	if a.IsNull.Raw == "true" {
		return SymVal{IsNull: True, Val: RealLit(0), Type: schema.TypeFloat}
	}
	// Exact identity: rounding an integer or fixed-scale NUMERIC(p, s_a) with s_a <= scale is a no-op!
	if a.Type == schema.TypeInt && scale >= 0 {
		return SymVal{IsNull: a.IsNull, Val: ToReal(a.Val), Type: schema.TypeFloat, Scale: scale, HasFixedScale: true, ScaledInt: Mul(a.Val, BigIntLit(Pow10BigInt(scale)))}
	}
	if a.HasFixedScale && a.Scale <= scale {
		res := a
		res.Type = schema.TypeFloat
		res.Scale = scale
		if scale > a.Scale && a.ScaledInt.Raw != "" {
			res.ScaledInt = Mul(a.ScaledInt, BigIntLit(Pow10BigInt(scale-a.Scale)))
		}
		return res
	}
	// Pure LIA rounding when narrowing a fixed-scale NUMERIC(p, s_a) to smaller scale (s_a > scale >= 0).
	if a.HasFixedScale && a.ScaledInt.Raw != "" && scale >= 0 && a.Scale > scale {
		dBig := Pow10BigInt(a.Scale - scale)
		halfBig := new(big.Int).Rsh(dBig, 1)
		dTerm := BigIntLit(dBig)
		halfTerm := BigIntLit(halfBig)
		x := a.ScaledInt
		posRounded := Term{Raw: "(div " + Add(x, halfTerm).Raw + " " + dTerm.Raw + ")", Sort: SortInt}
		negRounded := Neg(Term{Raw: "(div " + Add(Neg(x), halfTerm).Raw + " " + dTerm.Raw + ")", Sort: SortInt})
		k := e.sc.Bind("rndia", Ite(Gte(x, Zero), posRounded, negRounded))
		e.sc.nextID++
		out := e.sc.DeclareConst(fmt.Sprintf("rnd_%d", e.sc.nextID), SortReal)
		if scale == 0 {
			e.sc.Assert(Implies(Not(a.IsNull), Eq(out, ToReal(k))))
		} else {
			e.sc.Assert(Implies(Not(a.IsNull), Eq(Mul(out, Pow10RealTerm(scale)), ToReal(k))))
		}
		e.sc.Assert(Implies(a.IsNull, Eq(out, RealLit(0))))
		return SymVal{IsNull: a.IsNull, Val: out, Type: schema.TypeFloat, Scale: scale, HasFixedScale: true, ScaledInt: k}
	}

	// General Real rounding: linear floor inequalities on fresh integer k.
	r := ToReal(a.Val)
	var scaled Term
	if scale == 0 {
		scaled = r
	} else if scale > 0 {
		scaled = Mul(r, Pow10RealTerm(scale))
	} else {
		scaled = RealDiv(r, Pow10RealTerm(-scale))
	}
	scaled = e.sc.Bind("rsc", scaled)

	e.sc.nextID++
	k := e.sc.DeclareConst(fmt.Sprintf("rndk_%d", e.sc.nextID), SortInt)
	half := RealLit(0.5)
	one := RealLit(1.0)
	posY := Add(scaled, half)
	negY := Add(Neg(scaled), half)
	posCond := And(Lte(ToReal(k), posY), Lt(posY, Add(ToReal(k), one)))
	negCond := And(Lte(Neg(ToReal(k)), negY), Lt(negY, Add(Neg(ToReal(k)), one)))
	e.sc.Assert(Implies(Not(a.IsNull), Ite(Gte(scaled, RealLit(0)), posCond, negCond)))
	e.sc.Assert(Implies(a.IsNull, Eq(k, Zero)))

	e.sc.nextID++
	out := e.sc.DeclareConst(fmt.Sprintf("rnd_%d", e.sc.nextID), SortReal)
	if scale == 0 {
		e.sc.Assert(Eq(out, ToReal(k)))
	} else if scale > 0 {
		e.sc.Assert(Eq(Mul(out, Pow10RealTerm(scale)), ToReal(k)))
	} else {
		e.sc.Assert(Eq(out, Mul(ToReal(k), Pow10RealTerm(-scale))))
	}
	return SymVal{
		IsNull:        a.IsNull,
		Val:           out,
		Type:          schema.TypeFloat,
		Scale:         scale,
		HasFixedScale: scale >= 0,
		ScaledInt:     k,
	}
}

// applyCast applies CastExpr including NUMERIC(p, s) rounding and INT bit-width overflow tracking.
func (e *encoder) applyCast(c *ir.CastExpr, a SymVal) SymVal {
	if c.TargetType == schema.TypeFloat && c.Precision > 0 && (e.req.StrictNumeric || c.Scale >= 0) {
		res := e.applyRound(a, c.Scale)
		res.Precision = c.Precision
		res.Scale = c.Scale
		return res
	}
	res := e.coerceType(a, c.TargetType)
	if c.BitWidth > 0 {
		res.BitWidth = c.BitWidth
		e.recordIntOverflow(res)
	}
	return res
}

// encodeExcludedModels adds CEGAR blocking clauses excluding previously refuted spurious models.
func (e *encoder) encodeExcludedModels() {
	for _, ex := range e.req.ExcludedModels {
		var matchAll []Term
		for _, tbl := range ex.Tables {
			rel, ok := e.baseTables[strings.ToLower(tbl.Table)]
			if !ok {
				continue
			}
			for i := 0; i < len(rel.Rows); i++ {
				if i >= len(tbl.Rows) {
					matchAll = append(matchAll, rel.Rows[i].Del)
					continue
				}
				matchAll = append(matchAll, Not(rel.Rows[i].Del))
				row := tbl.Rows[i]
				for c := 0; c < len(rel.Rows[i].Cols) && c < len(row); c++ {
					col := rel.Rows[i].Cols[c]
					if row[c] == nil {
						matchAll = append(matchAll, col.IsNull)
					} else {
						matchAll = append(matchAll, Not(col.IsNull))
						if lit, ok := e.anyToTerm(row[c], col.Type); ok {
							matchAll = append(matchAll, Eq(col.Val, lit))
						}
					}
				}
			}
		}
		if len(matchAll) > 0 {
			e.sc.Assert(Not(And(matchAll...)))
		}
	}
}

func (e *encoder) anyToTerm(v any, tp schema.DataType) (Term, bool) {
	switch val := v.(type) {
	case bool:
		return BoolLit(val), true
	case int:
		return IntLit(int64(val)), true
	case int64:
		if tp == schema.TypeFloat {
			return ToReal(IntLit(val)), true
		}
		return IntLit(val), true
	case json.Number:
		return exactNumber(val.String(), dataTypeToSort(tp))
	case float64:
		if tp == schema.TypeInt {
			return IntLit(int64(val)), true
		}
		return RealLit(val), true
	case string:
		if tp == schema.TypeFloat || tp == schema.TypeInt {
			return exactNumber(val, dataTypeToSort(tp))
		}
		if tp == schema.TypeDate {
			return IntLit(e.internDate(val)), true
		}
		if tp == schema.TypeTimestamp {
			return IntLit(e.internTimestamp(val)), true
		}
		return IntLit(e.internString(val)), true
	default:
		return Term{}, false
	}
}

func intBitWidthBounds(bw int) (minT, maxT Term, ok bool) {
	switch bw {
	case 8:
		return IntLit(-128), IntLit(127), true
	case 16:
		return IntLit(-32768), IntLit(32767), true
	case 24:
		return IntLit(-8388608), IntLit(8388607), true
	case 32:
		return IntLit(-2147483648), IntLit(2147483647), true
	case 64:
		return Term{Raw: "(- 9223372036854775808)", Sort: SortInt}, IntLit(9223372036854775807), true
	default:
		return Term{}, Term{}, false
	}
}

func containsWindowExpr(e ir.Expr) bool {
	if e == nil {
		return false
	}
	switch n := e.(type) {
	case *ir.WindowExpr:
		return true
	case *ir.UnaryExpr:
		return containsWindowExpr(n.Arg)
	case *ir.BinaryExpr:
		return containsWindowExpr(n.Left) || containsWindowExpr(n.Right)
	case *ir.CaseExpr:
		for _, w := range n.Whens {
			if containsWindowExpr(w.Cond) || containsWindowExpr(w.Result) {
				return true
			}
		}
		return containsWindowExpr(n.Else)
	case *ir.CoalesceExpr:
		for _, a := range n.Args {
			if containsWindowExpr(a) {
				return true
			}
		}
	case *ir.NullIfExpr:
		return containsWindowExpr(n.Left) || containsWindowExpr(n.Right)
	case *ir.CastExpr:
		return containsWindowExpr(n.Arg)
	case *ir.RoundExpr:
		return containsWindowExpr(n.Arg)
	}
	return false
}
