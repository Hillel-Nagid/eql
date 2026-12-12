package ir

// CompareRows builds a SQL row comparison over equally sized, nonempty
// operands. The frontend uses it for explicit constructors and the SMT
// encoder for symbolic subquery rows. combine must implement SQL 3VL.
func CompareRows[T any](op BinaryOp, left, right []T, combine func(BinaryOp, T, T) T) T {
	last := len(left) - 1
	result := combine(op, left[last], right[last])
	for i := last - 1; i >= 0; i-- {
		a, b := left[i], right[i]
		switch op {
		case BinEq, BinNullSafeEq:
			result = combine(BinAnd, combine(op, a, b), result)
		case BinNeq, BinIsDistinctFrom:
			result = combine(BinOr, combine(op, a, b), result)
		case BinLt, BinLte, BinGt, BinGte:
			// Only the last field uses the inclusive comparator. An
			// undecidable prefix yields UNKNOWN regardless of later fields.
			strict := BinLt
			if op == BinGt || op == BinGte {
				strict = BinGt
			}
			tie := combine(BinAnd, combine(BinEq, a, b), result)
			result = combine(BinOr, combine(strict, a, b), tie)
		}
	}
	return result
}
