package smt

import (
	"fmt"
	"strings"

	"eql/pkg/dialect"
	"eql/pkg/ir"
	"eql/pkg/schema"
)

const microsPerDay = ir.MicrosPerDay

// Floor, not SQL's truncate-toward-zero integer division: the instant one
// microsecond before the Unix epoch falls on day -1.
func floorDiv(v Term, divisor int64) Term {
	return ApplyFun("div", SortInt, v, IntLit(divisor))
}

func (e *encoder) temporalInRange(c schema.Column, v Term) Term {
	// Half-open bounds retain the entire last second, including fractions.
	if e.req.Dialect == dialect.MySQL {
		if c.Type == schema.TypeDate {
			return And(Gte(v, IntLit(-354285)), Lt(v, IntLit(2932897))) // 1000..9999
		}
		if strings.HasPrefix(strings.ToUpper(strings.TrimSpace(c.RawType)), "TIMESTAMP") {
			return And(Gte(v, IntLit(1_000_000)), Lt(v, IntLit(2_147_483_648_000_000)))
		}
		return And(Gte(v, IntLit(-354285*microsPerDay)), Lt(v, IntLit(2932897*microsPerDay)))
	}
	// PostgreSQL's finite ranges start on Julian day zero. Its timestamp
	// upper bound in Unix microseconds exceeds int64; multiply inside SMT.
	const unixEpochJulian = 2440588
	if c.Type == schema.TypeDate {
		return And(Gte(v, IntLit(-unixEpochJulian)), Lt(v, IntLit(2147483494-unixEpochJulian)))
	}
	return And(Gte(v, IntLit(-unixEpochJulian*microsPerDay)),
		Lt(v, Mul(IntLit(109203528-unixEpochJulian), IntLit(microsPerDay))))
}

func (e *encoder) applyTemporalFunc(fn *ir.FuncExpr, args []SymVal) (SymVal, bool) {
	switch fn.Name {
	case ir.TemporalClock:
		e.sc.DeclareFun("eql_current_timestamp", nil, SortInt)
		v := ApplyFun("eql_current_timestamp", SortInt)
		e.applyTemporalColumnBounds(schema.Column{Type: schema.TypeTimestamp}, False, False, v)
		return SymVal{Type: schema.TypeTimestamp, Val: v, IsNull: False}, true
	case ir.TemporalConvertTZ:
		ts := e.coerceType(args[0], schema.TypeTimestamp)
		utc := Sub(ts.Val, args[1].Val)
		// MySQL leaves out-of-range inputs unchanged. The supported
		// upper endpoint depends on the 8.0 patch level and platform.
		// Quantify over both server behaviors, shared by the two queries.
		e.sc.DeclareFun("eql_wide_convert_tz", nil, SortBool)
		end := Ite(ApplyFun("eql_wide_convert_tz", SortBool),
			IntLit(32_536_771_200_000_000), IntLit(2_147_483_648_000_000))
		valid := And(Gte(utc, IntLit(1_000_000)), Lt(utc, end))
		ts.Val = Ite(valid, Add(utc, args[2].Val), ts.Val)
		return ts, true
	case ir.TemporalShift:
		ts := e.coerceType(args[0], schema.TypeTimestamp)
		ts.Val = Add(ts.Val, args[1].Val)
		ts.IsNull = Or(ts.IsNull, args[1].IsNull)
		if e.req.Dialect == dialect.MySQL {
			// DATE_ADD returns a DATE/DATETIME (not a narrow TIMESTAMP)
			// and NULL on range overflow.
			ts.IsNull = Or(ts.IsNull, Not(e.temporalInRange(schema.Column{Type: ts.Type}, ts.Val)))
		}
		return e.coerceType(ts, fn.Type), true
	case ir.TemporalTrunc:
		ts := e.coerceType(args[0], schema.TypeTimestamp)
		// Normalized positive constant period and origin (ISO weeks start
		// on Monday, while the Unix epoch was a Thursday).
		period, origin := args[1].Val, args[2].Val
		bucket := ApplyFun("div", SortInt, Sub(ts.Val, origin), period)
		ts.Val = Add(Mul(bucket, period), origin)
		return ts, true
	case ir.TemporalCalendar:
		ts := e.coerceType(args[0], schema.TypeTimestamp)
		// Consecutive calendar starts partition the entire timeline. The
		// enclosing bucket is unique, even before 1970 and across leap days.
		e.sc.nextID++
		bucket := e.sc.DeclareConst(fmt.Sprintf("calendar_%d", e.sc.nextID), SortInt)
		months := args[1].Val
		start := e.calendarStart(Mul(bucket, months))
		end := e.calendarStart(Mul(Add(bucket, One), months))
		e.sc.Assert(And(Lte(start, ts.Val), Lt(ts.Val, end)))
		ts.Val = start
		return ts, true
	}
	return SymVal{}, false
}

// calendarStart maps a zero-based Gregorian month number to Unix microseconds.
// Counting from March puts leap day at the end of the year; month lengths
// follow the 153-day cycle (March..July). The Unix epoch is 719468 days
// after March 1 of astronomical year zero.
func (e *encoder) calendarStart(month Term) Term {
	march := Sub(month, IntLit(2))
	y := e.sc.Bind("calyear", floorDiv(march, 12))
	m := Sub(march, Mul(y, IntLit(12)))
	days := Add(Mul(y, IntLit(365)), floorDiv(y, 4), Neg(floorDiv(y, 100)), floorDiv(y, 400),
		floorDiv(Add(Mul(m, IntLit(153)), IntLit(2)), 5), IntLit(-719468))
	return e.sc.Bind("calstart", Mul(days, IntLit(microsPerDay)))
}
