package frontend

import (
	"fmt"
	"slices"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

func commonColumnType(a, b schema.DataType) (schema.DataType, bool) {
	switch {
	case a == b || b == schema.TypeUnknown:
		return a, true
	case a == schema.TypeUnknown:
		return b, true
	case a == schema.TypeInt && b == schema.TypeFloat, a == schema.TypeFloat && b == schema.TypeInt:
		return schema.TypeFloat, true
	case a == schema.TypeDate && b == schema.TypeTimestamp, a == schema.TypeTimestamp && b == schema.TypeDate:
		return schema.TypeTimestamp, true
	}
	return schema.TypeUnknown, false
}

func makeSetOp(l comparisonLowerer, op ir.SetOpType, left, right ir.Query) ir.Query {
	a, b := left.OutputAttrs(), right.OutputAttrs()
	if len(a) != len(b) {
		l.addBlocking(CodeColumnCountMismatch, CategorySchema, "SET_OP",
			fmt.Sprintf("set operation branch column count mismatch (%d vs %d)", len(a), len(b)),
			"ensure all UNION/INTERSECT/EXCEPT branches project the same number of columns")
		return nil
	}
	attrs := slices.Clone(a)
	for i := range attrs {
		tp, ok := commonColumnType(a[i].Type, b[i].Type)
		if !ok {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "SET_OP",
				fmt.Sprintf("cannot model set column %d coercion between %s and %s", i+1, a[i].Type, b[i].Type), "cast to a common type")
			return nil
		}
		attrs[i].Table = ""
		attrs[i].Type = tp
		attrs[i].Nullable = a[i].Nullable || b[i].Nullable
	}
	return &ir.SetOp{Op: op, Left: left, Right: right, Attrs: attrs}
}
