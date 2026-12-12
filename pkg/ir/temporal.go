package ir

// Temporal intrinsics use FuncExpr so ordinary expression visitors can descend
// into their inputs. They are interpreted by the encoder, never SQL UFs.
const (
	TemporalShift     = "temporal_shift"      // (date or timestamp, signed microseconds)
	TemporalConvertTZ = "temporal_convert_tz" // (datetime, from offset, to offset) in microseconds
	TemporalTrunc     = "temporal_trunc"      // (timestamp, unit in microseconds, origin)
	TemporalCalendar  = "temporal_calendar"   // (timestamp, months per bucket)
	TemporalClock     = "temporal_clock"      // one non-null instant per query pair
	MicrosPerDay      = 86_400_000_000
)
