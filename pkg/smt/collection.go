package smt

import (
	"eql/pkg/ir"
	"eql/pkg/schema"
)

// A finite sequence is represented by its first equal entry in the encoder's
// sequence pool. Equality is exact; no hash or unconstrained UF can collide.
// The ID survives sorting, joins, CTEs and scalar-subquery selection.
type orderedCollection struct {
	kind  schema.DataType
	rows  []SymTuple // active, sorted one-column rows followed by deleted slots
	bound []boundRow
}

func (c orderedCollection) equal(other orderedCollection) Term {
	if c.kind != other.kind {
		return False
	}
	a, b := c.rows, other.rows
	if len(a) > len(b) {
		a, b = b, a
	}
	var terms []Term
	for i, x := range a {
		y := b[i]
		v, w := x.Cols[0], y.Cols[0]
		eq := symValNullSafeEqStrict(v, w)
		if v.Type != w.Type {
			eq = And(v.IsNull, w.IsNull)
		}
		terms = append(terms, Eq(x.Del, y.Del), Or(x.Del, eq))
	}
	for _, y := range b[len(a):] {
		terms = append(terms, y.Del)
	}
	return And(terms...)
}

func (e *encoder) evalCollection(agg *ir.AggExpr, rows []SymTuple, members []Term) (SymVal, error) {
	keys := make([][]SymVal, len(rows))
	list := orderedCollection{kind: agg.Type, rows: make([]SymTuple, len(rows))}
	for i, row := range rows {
		active := members[i]
		if agg.Filter != nil {
			pred, err := e.evalExpr(agg.Filter, row)
			if err != nil {
				return SymVal{}, err
			}
			active = And(active, Not(pred.IsNull), toBoolTerm(pred.Val))
		}
		value, err := e.evalExpr(agg.Arg, row)
		if err != nil {
			return SymVal{}, err
		}
		list.rows[i] = SymTuple{Del: Not(active), Cols: []SymVal{value}}
		for _, key := range agg.OrderBy {
			v, err := e.evalExpr(key.Expr, row)
			if err != nil {
				return SymVal{}, err
			}
			keys[i] = append(keys[i], e.bindVal("ck", v))
		}
		// Never certify an arbitrary slot tie-breaker as SQL semantics.
		for j, earlier := range list.rows[:i] {
			tie := And(active, Not(earlier.Del), Not(symValNullSafeEqStrict(value, earlier.Cols[0])))
			for k, key := range keys[i] {
				tie = And(tie, symValNullSafeEqStrict(key, keys[j][k]))
			}
			e.ties = append(e.ties, tie)
		}
	}
	if len(rows) == 0 {
		return nullValOfType(agg.Type), nil
	}
	e.sortRows(list.rows, keys, agg.OrderBy)
	id := IntLit(int64(len(e.collections) + 1))
	for i := len(e.collections) - 1; i >= 0; i-- {
		id = e.sc.Bind("seq", Ite(list.equal(e.collections[i]), IntLit(int64(i+1)), id))
	}
	e.collections = append(e.collections, list)
	return SymVal{Type: agg.Type, IsNull: list.rows[0].Del, Val: id}, nil
}

func (e *encoder) decodeCollection(vals map[string]ModelVal, id int64) []any {
	var out []any
	for _, slot := range e.collections[id-1].bound {
		if vals[slot.delVar].BoolVal {
			break
		}
		var value any
		if !vals[slot.nullVar[0]].BoolVal {
			value = e.decodeScalar(vals[slot.valVar[0]], slot.types[0])
		}
		out = append(out, value)
	}
	return out
}
