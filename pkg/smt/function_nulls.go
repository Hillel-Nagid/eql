package smt

import (
	"eql/pkg/dialect"
	"eql/pkg/ir"
	"eql/pkg/schema"
)

// functionNulls returns the forced NULL condition and whether a deterministic
// NULL predicate is also needed (e.g. a regexp that may fail to match).
func (e *encoder) functionNulls(fn *ir.FuncExpr, args []SymVal, nulls []Term) (Term, bool) {
	mysql := e.req.Dialect == dialect.MySQL
	switch fn.Name {
	case "greatest", "least":
		if !mysql {
			return And(nulls...), false
		}
	case "concat_ws", "format":
		if len(nulls) > 0 && (fn.Name == "concat_ws" || !mysql) {
			return nulls[0], false
		}
	case "json_set":
		// NULL values are inserted as JSON nulls. A NULL document or path
		// propagates SQL NULL.
		var required []Term
		for i, n := range nulls {
			if i == 0 || i%2 == 1 {
				required = append(required, n)
			}
		}
		return Or(required...), true
	case "json_get", "json_get_text", "json_path", "json_path_text",
		"json_extract", "json_extract_path", "json_extract_path_text",
		"jsonb_extract_path", "jsonb_extract_path_text", "json_value",
		"json_keys", "regexp_substr":
		return Or(nulls...), true
	case "substring":
		if !mysql && len(args) >= 2 && args[1].Type != schema.TypeInt {
			return Or(nulls...), true // PostgreSQL substring(text FROM pattern)
		}
	case "json_length", "json_contains":
		return Or(nulls...), len(args) > 1 && (fn.Name == "json_length" || len(args) > 2)
	case "sqrt", "ln", "log", "log10", "pow", "power", "exp",
		"unhex", "sha2", "lpad", "rpad", "repeat", "space", "char",
		"str_to_date", "from_unixtime", "to_date_part", "last_day", "date_format",
		"date_add", "date_sub", "adddate", "subdate", "timestampadd", "timestampdiff",
		"year", "month", "day", "dayofmonth", "dayofweek", "dayofyear", "week", "weekday",
		"quarter", "hour", "minute", "second", "microsecond", "unix_timestamp":
		if mysql {
			if fn.Name == "char" {
				return False, true
			}
			return Or(nulls...), true
		}
	}
	if fn.StrictNull {
		return Or(nulls...), false
	}
	return False, false
}
