package smt

import (
	"fmt"
	"math/big"
	"strings"

	"eql/pkg/dialect"
	"eql/pkg/ir"
	"eql/pkg/schema"
)

// ExcludedDB represents a concrete base-database model rejected by live DB validation
// (used as a CEGAR blocking clause on subsequent Z3 iterations).
type ExcludedDB struct {
	Tables []CounterexampleTable
	Params map[string]any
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
		r.windows, r.windowIdx = winCache, i
		cols := make([]SymVal, len(proj.Items))
		for j, it := range proj.Items {
			v, err := e.evalExpr(it.Expr, r)
			if err != nil {
				return nil, err
			}
			cols[j] = e.bindVal("p", v)
		}
		rows[i] = SymTuple{Del: r.Del, Cols: cols}
	}
	rel := &SymRel{Attrs: proj.Attrs, Rows: rows}
	if proj.Distinct {
		rel = e.deduplicate(rel)
	}
	return rel, nil
}

// evalWindowExprAll computes one WindowExpr across all N rows in O(N^2) quantifier-free SMT.
func (e *encoder) evalWindowExprAll(w *ir.WindowExpr, rows []SymTuple) ([]SymVal, error) {
	previous := e.active
	defer func() { e.active = previous }()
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

	var values []SymVal
	switch w.Func {
	case ir.WinLag, ir.WinLead, ir.WinFirstValue, ir.WinLastValue:
		values = make([]SymVal, n)
		for j, r := range rows {
			v, err := e.evalExpr(w.Arg, r)
			if err != nil {
				return nil, err
			}
			values[j] = e.bindVal("warg", e.coerceType(v, w.Type))
		}
	}

	switch w.Func {
	case ir.WinLag, ir.WinLead:
		// Offsets address the entire partition, independent of frame. A
		// present NULL is a result, not a reason to use the default.
		for i, r := range rows {
			target := Sub(posInPart[i], IntLit(w.Offset))
			if w.Func == ir.WinLead {
				target = Add(posInPart[i], IntLit(w.Offset))
			}
			v := nullValOfType(w.Type)
			found := make([]Term, n)
			for j := range rows {
				found[j] = e.sc.Bind("wmatch", And(Not(rows[j].Del), samePart[i][j], Eq(posInPart[j], target)))
				v = iteSymVal(found[j], values[j], v)
			}
			if w.Default != nil {
				present := Or(found...)
				r.Del = Or(r.Del, present)
				fallback, err := e.evalExpr(w.Default, r)
				if err != nil {
					return nil, err
				}
				v = iteSymVal(present, v, e.coerceType(fallback, w.Type))
			}
			out[i] = e.bindVal("wnav", v)
		}
		return out, nil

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

	case ir.WinCount, ir.WinSum, ir.WinAvg, ir.WinMin, ir.WinMax, ir.WinFirstValue, ir.WinLastValue,
		ir.WindowFunc(ir.AggArray), ir.WindowFunc(ir.AggJSON), ir.WindowFunc(ir.AggJSONB):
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
		default:
			af = ir.AggFunc(w.Func)
		}
		aggExpr := &ir.AggExpr{
			Func:     af,
			Arg:      w.Arg,
			Star:     w.Star,
			Distinct: w.Distinct,
			Type:     w.Type,
		}
		if ir.IsCollection(w.Type) {
			aggExpr.OrderBy = w.OrderBy
			if w.Frame != nil && w.Frame.Mode == ir.FrameRows {
				// ROWS can split peers even when the frame itself has no
				// ties. Require deterministic positions within the partition.
				for i, row := range rows {
					for j, prev := range rows[:i] {
						e.ties = append(e.ties, And(Not(row.Del), Not(prev.Del), samePart[i][j], eqOrd[i][j]))
					}
				}
			}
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
			if w.Func == ir.WinFirstValue || w.Func == ir.WinLastValue {
				// Fold over slot order, retaining the extreme position, not
				// the extreme value. Empty frames yield a typed NULL.
				best := IntLit(int64(n))
				if w.Func == ir.WinLastValue {
					best = IntLit(-1)
				}
				v := nullValOfType(w.Type)
				for j, member := range inFrame {
					better := Lt(posInPart[j], best)
					if w.Func == ir.WinLastValue {
						better = Gt(posInPart[j], best)
					}
					take := e.sc.Bind("wtake", And(member, better))
					best = e.sc.Bind("wbest", Ite(take, posInPart[j], best))
					v = iteSymVal(take, values[j], v)
				}
				out[i] = e.bindVal("wv", v)
				continue
			}
			outer := e.active
			e.active = And(outer, Not(rows[i].Del))
			v, err := e.evalAggFunc(aggExpr, rows, inFrame)
			e.active = outer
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
			aLtB = e.lessThan(b, a)
		} else {
			aLtB = e.lessThan(a, b)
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
		equal := Or(bothNull, And(bothNonNull, e.symValEqVal(a, b)))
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
		outer := e.active
		e.active = And(outer, Not(left.Rows[i].Del))
		rightI, err := e.evalQuery(j.Right)
		e.active = outer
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
				pv, err := e.evalExpr(j.On, SymTuple{Del: Not(bothActive), Cols: combined})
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

// Apply the same SQL domains to columns, parameters and array elements.
func (e *encoder) applyInputBounds(key string, del Term, col *SymVal) {
	if e.req.Parameters != nil && e.req.Parameters.Inputs[key].ExplicitType {
		e.constrainNumeric(del, col)
		return
	}
	e.applyNumericBounds(del, col)
}

func (e *encoder) applyNumericBounds(del Term, col *SymVal) {
	if !e.req.StrictNumeric && !e.req.CheckOverflow {
		return
	}
	e.constrainNumeric(del, col)
}

func (e *encoder) constrainNumeric(del Term, col *SymVal) {
	activeNonNull := And(Not(del), Not(col.IsNull))
	if col.Type == schema.TypeInt && col.BitWidth > 0 {
		minT, maxT, ok := intBitWidthBounds(col.BitWidth, col.Unsigned)
		if ok {
			e.sc.Assert(Implies(activeNonNull, And(Gte(col.Val, minT), Lte(col.Val, maxT))))
		}
	}
	if col.Type == schema.TypeFloat && col.Precision > 0 && col.Precision <= 1000 && col.Scale >= -1000 && col.Scale <= 1000 {
		// Constrain NUMERIC(p, s) to exact base-10 multiples of 10^-s in [-(10^p - 1), 10^p - 1]
		// using arbitrary-precision big.Int literals (handles NUMERIC(19,4), NUMERIC(36,18), etc.).
		scaled := e.sc.DeclareConst("dec_"+col.Val.Raw, SortInt)
		maxScaled := BigIntLit(new(big.Int).Sub(Pow10BigInt(col.Precision), big.NewInt(1)))
		minScaled := Neg(maxScaled)
		if col.Unsigned {
			minScaled = Zero
		}
		e.sc.Assert(Implies(activeNonNull, And(Gte(scaled, minScaled), Lte(scaled, maxScaled))))
		e.sc.Assert(Implies(Not(activeNonNull), Eq(scaled, Zero)))
		if col.Scale < 0 {
			e.sc.Assert(Implies(activeNonNull, Eq(col.Val, Mul(ToReal(scaled), Pow10RealTerm(-col.Scale)))))
		} else {
			e.sc.Assert(Implies(activeNonNull, Eq(Mul(col.Val, Pow10RealTerm(col.Scale)), ToReal(scaled))))
		}
		col.HasFixedScale = true
		col.ScaledInt = scaled
	}
}

const (
	errOverflow int64 = iota + 1
	errDivisionByZero
	errCardinality
)

// Keep the first runtime error in evaluation order, not a constraint that
// silently excludes the database or a placeholder result (e.g. NULL).
func (e *encoder) recordError(kind int64, condition Term) {
	if e.curQuery == 0 {
		return
	}
	code := &e.errors[e.curQuery-1]
	raised := And(e.active, condition, Eq(*code, Zero))
	*code = e.sc.Bind("err", Ite(raised, IntLit(kind), *code))
}

func (e *encoder) recordIntOverflow(res SymVal) {
	if !e.req.CheckOverflow || res.Type != schema.TypeInt || res.BitWidth <= 0 || res.Val.Sort != SortInt {
		return
	}
	minT, maxT, ok := intBitWidthBounds(res.BitWidth, res.Unsigned)
	if !ok {
		return
	}
	e.recordError(errOverflow, And(Not(res.IsNull), Or(Lt(res.Val, minT), Gt(res.Val, maxT))))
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
	if c.TargetType == schema.TypeFloat && c.Precision > 0 {
		res := e.applyRound(a, c.Scale)
		res.Precision = c.Precision
		res.Scale = c.Scale
		if res.ScaledInt.Raw != "" {
			limit := BigIntLit(Pow10BigInt(c.Precision))
			if e.req.Dialect == dialect.MySQL {
				// MySQL SELECT clips DECIMAL casts to the representable range.
				hi := Sub(limit, One)
				lo := Neg(hi)
				k := res.ScaledInt
				res.ScaledInt = e.sc.Bind("clip", Ite(Lt(k, lo), lo, Ite(Gt(k, hi), hi, k)))
				res.Val = RealDiv(ToReal(res.ScaledInt), Pow10RealTerm(c.Scale))
			} else if e.req.CheckOverflow {
				e.recordError(errOverflow, And(Not(res.IsNull), Gte(Abs(res.ScaledInt), limit)))
			}
		}
		return res
	}
	if c.TargetType == schema.TypeInt && a.Val.Sort == SortReal {
		a = e.applyRound(a, 0)
		a = SymVal{IsNull: a.IsNull, Val: ToInt(a.Val), Type: schema.TypeInt}
	}
	res := e.coerceType(a, c.TargetType)
	if c.BitWidth > 0 {
		res.BitWidth, res.Unsigned = c.BitWidth, c.Unsigned
		if e.req.Dialect == dialect.MySQL && c.BitWidth == 64 && res.Type == schema.TypeInt {
			// SIGNED/UNSIGNED casts reinterpret the low 64 bits.
			lo, _, _ := intBitWidthBounds(64, c.Unsigned)
			v := Sub(res.Val, lo)
			res.Val = Add(lo, Term{Raw: "(mod " + v.Raw + " 18446744073709551616)", Sort: SortInt})
		}
		e.recordIntOverflow(res)
	}
	return res
}

// encodeExcludedModels only blocks complete, losslessly representable assignments.
// Both base tables and arrays use active-prefix symmetry breaking.
func (e *encoder) encodeExcludedModels() error {
	for _, ex := range e.req.ExcludedModels {
		if len(ex.Tables) != len(e.baseTables) || len(ex.Params) != len(e.params)+len(e.arrays) {
			return fmt.Errorf("cannot exclude incomplete database or parameter assignment")
		}
		var matchAll []Term
		match := func(col SymVal, value any) error {
			if value == nil {
				matchAll = append(matchAll, col.IsNull)
				return nil
			}
			// Never re-intern synthetic strings/dates or round a real to an
			// approximate literal. We cannot recover those solver terms.
			var lit Term
			switch v := value.(type) {
			case bool:
				if col.Type == schema.TypeBool {
					lit = BoolLit(v)
				}
			case int64:
				if col.Type == schema.TypeInt {
					lit = IntLit(v)
				}
			case int:
				if col.Type == schema.TypeInt {
					lit = IntLit(int64(v))
				}
			}
			if lit.Raw == "" {
				return fmt.Errorf("cannot losslessly exclude %s value (%T)", col.Type, value)
			}
			matchAll = append(matchAll, Not(col.IsNull), Eq(col.Val, lit))
			return nil
		}
		seen := make(map[string]bool)
		for _, tbl := range ex.Tables {
			name := strings.ToLower(tbl.Table)
			rel := e.baseTables[name]
			if rel == nil || seen[name] || len(tbl.Rows) > len(rel.Rows) || len(tbl.Columns) != len(rel.Attrs) {
				return fmt.Errorf("invalid table %q in exclusion", name)
			}
			seen[name] = true
			for i, attr := range rel.Attrs {
				if tbl.Columns[i] != attr.Name {
					return fmt.Errorf("column mismatch excluding %s.%s", name, attr.Name)
				}
			}
			for i, slot := range rel.Rows {
				if i >= len(tbl.Rows) {
					matchAll = append(matchAll, slot.Del)
					continue
				}
				row := tbl.Rows[i]
				if len(row) != len(slot.Cols) {
					return fmt.Errorf("incomplete row excluding %s", name)
				}
				matchAll = append(matchAll, Not(slot.Del))
				for j, col := range slot.Cols {
					if err := match(col, row[j]); err != nil {
						return err
					}
				}
			}
		}
		for _, name := range e.paramOrder {
			v, ok := ex.Params[name]
			if !ok || e.arrays[name] != nil {
				return fmt.Errorf("missing or ambiguous parameter %q in exclusion", name)
			}
			if err := match(e.params[name], v); err != nil {
				return err
			}
		}
		for _, name := range e.arrayOrder {
			arr := e.arrays[name]
			v, ok := ex.Params[name]
			if !ok {
				return fmt.Errorf("missing array %q in exclusion", name)
			}
			if v == nil {
				matchAll = append(matchAll, arr.IsNull)
				continue
			}
			items, ok := v.([]any)
			if !ok || len(items) > len(arr.Elems) {
				return fmt.Errorf("invalid array %q in exclusion", name)
			}
			matchAll = append(matchAll, Not(arr.IsNull))
			for i, el := range arr.Elems {
				if i >= len(items) {
					matchAll = append(matchAll, el.Del)
					continue
				}
				matchAll = append(matchAll, Not(el.Del))
				if err := match(el.Cols[0], items[i]); err != nil {
					return err
				}
			}
		}
		if len(matchAll) == 0 {
			return fmt.Errorf("cannot exclude an empty assignment")
		}
		e.sc.Assert(Not(And(matchAll...)))
	}
	return nil
}

func intBitWidthBounds(bw int, unsigned bool) (minT, maxT Term, ok bool) {
	if bw <= 0 || bw > 64 {
		return Term{}, Term{}, false
	}
	minT = Zero
	if !unsigned {
		bw--
	}
	limit := new(big.Int).Lsh(big.NewInt(1), uint(bw))
	if !unsigned {
		minT = Neg(BigIntLit(limit))
	}
	return minT, BigIntLit(limit.Sub(limit, big.NewInt(1))), true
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
