package frontend

import (
	"math"
	"strconv"
	"strings"
	"time"

	pg_query "github.com/pganalyze/pg_query_go/v18"

	"eql/pkg/dialect"
	"eql/pkg/ir"
	"eql/pkg/schema"
)

func isUTCZone(zone string) bool {
	switch strings.ToUpper(strings.TrimSpace(zone)) {
	case "UTC", "GMT", "ETC/UTC", "+00:00", "-00:00":
		return true
	}
	return false
}

func temporalType(t schema.DataType) bool {
	return t == schema.TypeDate || t == schema.TypeTimestamp
}

func temporalInt(v int64) ir.Expr {
	return &ir.Literal{Type: schema.TypeInt, IntVal: v}
}

func temporalCast(arg ir.Expr, target schema.DataType) ir.Expr {
	if arg.ExprType() == target {
		return arg
	}
	return &ir.CastExpr{Arg: arg, TargetType: target}
}

func temporalTrunc(arg ir.Expr, period int64) ir.Expr {
	var origin int64
	if period == 7*ir.MicrosPerDay {
		origin = -3 * ir.MicrosPerDay // Monday, 1969-12-29
	}
	return &ir.FuncExpr{Name: ir.TemporalTrunc, Type: schema.TypeTimestamp, StrictNull: true,
		Args: []ir.Expr{arg, temporalInt(period), temporalInt(origin)}}
}

func symbolicClock(d dialect.Dialect, date bool) ir.Expr {
	var clock ir.Expr = &ir.FuncExpr{Name: ir.TemporalClock, Type: schema.TypeTimestamp}
	if date {
		return temporalCast(clock, schema.TypeDate)
	}
	if d == dialect.MySQL {
		return temporalTrunc(clock, 1_000_000) // NOW() defaults to whole seconds.
	}
	return clock
}

func fixedUnit(unit string) int64 {
	switch strings.TrimSuffix(strings.ToLower(unit), "s") {
	case "microsecond":
		return 1
	case "millisecond":
		return 1_000
	case "second":
		return 1_000_000
	case "minute":
		return 60_000_000
	case "hour":
		return 3_600_000_000
	case "day":
		return ir.MicrosPerDay
	case "week":
		return 7 * ir.MicrosPerDay
	}
	return 0
}

// Reject unsupported units, fractional/compound quantities and overflow
// instead of using the interned string ID as an integer interval.
func fixedShift(arg ir.Expr, amount int64, unit string, subtract bool, d dialect.Dialect) ir.Expr {
	step := fixedUnit(unit)
	if !temporalType(arg.ExprType()) || step == 0 || amount > math.MaxInt64/step || amount < -math.MaxInt64/step {
		return nil
	}
	if subtract {
		amount = -amount
	}
	tp := schema.TypeTimestamp
	if d == dialect.MySQL && arg.ExprType() == schema.TypeDate && step >= ir.MicrosPerDay {
		tp = schema.TypeDate
	}
	return &ir.FuncExpr{Name: ir.TemporalShift, Type: tp, StrictNull: true,
		Args: []ir.Expr{arg, temporalInt(amount * step)}}
}

func pgInterval(n *pg_query.Node) bool {
	tc := n.GetTypeCast()
	return tc != nil && strings.EqualFold(pgExtractTypeName(tc.GetTypeName()), "interval")
}

func (l *pgLowerer) lowerInterval(base, delta *pg_query.Node, subtract bool, sc *Scope, allowAgg bool) ir.Expr {
	arg := l.lowerExpr(base, sc, allowAgg)
	if arg == nil {
		return nil
	}
	tc := delta.GetTypeCast()
	fields := strings.Fields(tc.GetArg().GetAConst().GetSval().GetSval())
	mods := tc.GetTypeName().GetTypmods()
	if len(mods) == 1 && len(fields) == 1 {
		// Single-field SQL qualifiers, e.g. INTERVAL '1' DAY. The parser
		// encodes these as a bitmask (PostgreSQL utils/datetime.h).
		unit := map[int32]string{1 << 3: "day", 1 << 10: "hour", 1 << 11: "minute", 1 << 12: "second"}
		fields = append(fields, unit[mods[0].GetAConst().GetIval().GetIval()])
	} else if len(mods) != 0 {
		fields = nil
	}
	if len(fields) == 2 {
		if count, err := strconv.ParseInt(fields[0], 10, 64); err == nil {
			if shift := fixedShift(arg, count, fields[1], subtract, dialect.Postgres); shift != nil {
				return shift
			}
		}
	}
	l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "INTERVAL",
		"only a fixed integer interval (microseconds through weeks) on a date or timestamp is supported", "")
	return nil
}

func mysqlShift(fn string, args []ir.Expr) ir.Expr {
	if len(args) != 3 {
		return nil
	}
	base, unit := args[0], args[2]
	if fn == "TIMESTAMPADD" {
		base, unit = unit, base
	}
	u, unitOK := unit.(*ir.Literal)
	amount, amountOK := args[1].(*ir.Literal)
	if neg, ok := args[1].(*ir.UnaryExpr); ok && neg.Op == ir.UnaryNeg {
		if lit, ok := neg.Arg.(*ir.Literal); ok && !lit.IsNull && lit.Type == schema.TypeInt && lit.Exact == "" && lit.IntVal >= 0 {
			amount, amountOK = &ir.Literal{Type: schema.TypeInt, IntVal: -lit.IntVal}, true
		}
	}
	if !unitOK || !amountOK || amount.Type != schema.TypeInt || amount.IsNull || amount.Exact != "" {
		return nil
	}
	return fixedShift(base, amount.IntVal, u.StrVal, fn == "DATE_SUB" || fn == "SUBDATE", dialect.MySQL)
}

// Named zones depend on the server's time-zone tables. Accept only explicit
// offsets in the portable MySQL 8.0 range, in microseconds east of UTC.
func mysqlOffset(arg ir.Expr) (int64, bool) {
	lit, ok := arg.(*ir.Literal)
	if !ok || lit.IsNull || lit.Type != schema.TypeString {
		return 0, false
	}
	s := lit.StrVal
	if len(s) != 6 || s[0] != '+' && s[0] != '-' || s[3] != ':' ||
		!isDigit(s[1]) || !isDigit(s[2]) || !isDigit(s[4]) || !isDigit(s[5]) {
		return 0, false
	}
	h, _ := strconv.Atoi(s[1:3])
	m, _ := strconv.Atoi(s[4:])
	if h > 12 || m >= 60 {
		return 0, false
	}
	offset := int64(h*60+m) * 60_000_000
	if s[0] == '-' {
		offset = -offset
	}
	return offset, true
}

// Exact temporal functions are lowered before the UF registry. Unknown
// zones, dynamic units and non-temporal overloads are deliberately blocked:
// a total strict UF would be unsound for invalid inputs and NULL-on-error.
func lowerTemporalFunc(d dialect.Dialect, fn string, args []ir.Expr) (ir.Expr, bool) {
	switch fn {
	case "DATE":
		if len(args) == 1 {
			if lit, ok := args[0].(*ir.Literal); ok && lit.IsNull {
				return &ir.Literal{IsNull: true, Type: schema.TypeDate}, true
			}
		}
		if len(args) == 1 && temporalType(args[0].ExprType()) {
			return temporalCast(args[0], schema.TypeDate), true
		}
	case "DATE_TRUNC":
		if d == dialect.Postgres && (len(args) == 2 || len(args) == 3) && temporalType(args[1].ExprType()) {
			if len(args) == 3 {
				zone, ok := args[2].(*ir.Literal)
				if !ok || !isUTCZone(zone.StrVal) {
					return nil, true
				}
			}
			if unit, ok := args[0].(*ir.Literal); ok {
				if period := fixedUnit(unit.StrVal); period > 0 {
					return temporalTrunc(args[1], period), true
				}
				months := map[string]int64{"month": 1, "quarter": 3, "year": 12}
				if n := months[strings.TrimSuffix(strings.ToLower(unit.StrVal), "s")]; n != 0 {
					return &ir.FuncExpr{Name: ir.TemporalCalendar, Type: schema.TypeTimestamp,
						StrictNull: true, Args: []ir.Expr{args[1], temporalInt(n)}}, true
				}
			}
		}
	case "TIMEZONE":
		if d == dialect.Postgres && len(args) == 2 && temporalType(args[1].ExprType()) {
			if zone, ok := args[0].(*ir.Literal); ok && isUTCZone(zone.StrVal) {
				return temporalCast(args[1], schema.TypeTimestamp), true
			}
		}
	case "CONVERT_TZ":
		if d == dialect.MySQL && len(args) == 3 && temporalType(args[0].ExprType()) {
			from, fromOK := mysqlOffset(args[1])
			to, toOK := mysqlOffset(args[2])
			if fromOK && toOK {
				return &ir.FuncExpr{Name: ir.TemporalConvertTZ, Type: schema.TypeTimestamp, StrictNull: true,
					Args: []ir.Expr{args[0], temporalInt(from), temporalInt(to)}}, true
			}
		}
	case "DATE_ADD", "DATE_SUB", "ADDDATE", "SUBDATE", "TIMESTAMPADD":
		if d == dialect.MySQL {
			return mysqlShift(fn, args), true
		}
	default:
		return nil, false
	}
	return nil, true
}

// Bare strings can be coerced to either TIMESTAMP or TIMESTAMPTZ by their
// context. Do not guess a meaning when the two interpretations disagree.
func validImplicitTime(s string, tp schema.DataType) bool {
	local := parseTemporalLiteral(s, tp, false)
	if local == nil {
		return false
	}
	if len(s) <= 19 || !strings.ContainsAny(s[19:], "+-") {
		return true
	}
	instant := parseTemporalLiteral(s, tp, true)
	return instant != nil && instant.StrVal == local.StrVal
}

// Distinguish the wall-clock fields of TIMESTAMP from the instant of
// TIMESTAMPTZ. A zone on a PostgreSQL TIMESTAMP literal is ignored.
func parseTemporalLiteral(s string, tp schema.DataType, zoned bool) *ir.Literal {
	s = strings.TrimSpace(s)
	if len(s) > 26 && s[19] == '.' && isDigit(s[26]) {
		return nil // don't silently round or truncate to microseconds
	}
	s = strings.Replace(s, "T", " ", 1)
	for _, layout := range []string{"2006-01-02", "2006-01-02 15:04", "2006-01-02 15:04:05",
		"2006-01-02 15:04:05Z07:00", "2006-01-02 15:04:05-07", "2006-01-02 15:04:05-0700"} {
		t, err := time.Parse(layout, s)
		if err != nil || t.Year() == 0 || t.Nanosecond()%1000 != 0 {
			continue
		}
		if zoned {
			t = t.UTC()
		}
		if t.Year() < 1 || t.Year() > 9999 {
			return nil
		}
		format := "2006-01-02"
		if tp == schema.TypeTimestamp {
			format += " 15:04:05.999999"
		}
		return &ir.Literal{Type: tp, StrVal: t.Format(format)}
	}
	return nil
}
