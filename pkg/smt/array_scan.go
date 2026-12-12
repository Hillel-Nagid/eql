package smt

import (
	"eql/pkg/ir"
	"eql/pkg/schema"
)

func (e *encoder) evalArrayScan(scan *ir.ArrayScan) (*SymRel, error) {
	inputs := make([][]SymTuple, len(scan.Inputs))
	size := 0
	for j, input := range scan.Inputs {
		if p := input.Param; p != nil {
			// Share slots with ANY/ALL, cardinality and every scan of this
			// parameter in either query. Active slots always form a prefix.
			inputs[j] = e.getOrCreateArray(p.Name, p.Type, p.Nullable, p.BitWidth).Elems
			for _, slot := range inputs[j] {
				col := slot.Cols[0]
				e.applyTemporalColumnBounds(schema.Column{Type: p.Type}, slot.Del, col.IsNull, col.Val)
				if minT, maxT, ok := intBitWidthBounds(p.BitWidth, p.Unsigned); ok && p.Type == schema.TypeInt {
					e.sc.Assert(And(Gte(col.Val, minT), Lte(col.Val, maxT)))
				}
			}
		} else {
			for _, el := range input.Elements {
				v, err := e.evalExpr(el, SymTuple{Del: False})
				if err != nil {
					return nil, err
				}
				v = e.coerceType(v, scan.Attrs[j].Type)
				inputs[j] = append(inputs[j], SymTuple{Del: False, Cols: []SymVal{v}})
			}
		}
		size = max(size, len(inputs[j]))
	}
	rows := make([]SymTuple, size)
	for i := range rows {
		cols := makeNullCols(scan.Attrs)
		del := True
		for j, input := range inputs {
			if i >= len(input) {
				continue
			}
			slot := input[i]
			del = And(del, slot.Del)
			cols[j] = iteSymVal(slot.Del, cols[j], slot.Cols[0])
			cols[j].BitWidth = scan.Attrs[j].BitWidth
		}
		if scan.Ordinality {
			cols[len(inputs)] = SymVal{IsNull: False, Val: IntLit(int64(i + 1)), Type: schema.TypeInt, BitWidth: 64}
		}
		rows[i] = SymTuple{Del: del, Cols: cols}
	}
	return &SymRel{Attrs: scan.Attrs, Rows: rows}, nil
}
