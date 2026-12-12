package frontend

import (
	"slices"
	"strings"

	"eql/pkg/dialect"
	"eql/pkg/schema"
)

// UFSpec describes a total deterministic SQL scalar function modeled as an
// SMT uninterpreted function.
type UFSpec struct {
	CanonicalName string
	ReturnType    schema.DataType
	StrictNull    bool // NULL inputs force NULL; some functions can also return NULL on non-NULL inputs
}

// isVolatileFunc reports whether fnUpper is a known non-deterministic,
// time-dependent, or session-dependent SQL function that must be rejected.
func isVolatileFunc(fnUpper string) bool {
	switch fnUpper {
	case "NOW", "CURRENT_TIMESTAMP", "CURRENT_DATE", "CURRENT_TIME",
		"CURDATE", "CURTIME", "LOCALTIME", "LOCALTIMESTAMP",
		"CLOCK_TIMESTAMP", "STATEMENT_TIMESTAMP", "TRANSACTION_TIMESTAMP",
		"TIMEOFDAY", "SYSDATE",
		"RANDOM", "RAND", "GEN_RANDOM_UUID", "UUID", "UUID_SHORT", "UUIDV4", "UUIDV7",
		"NEXTVAL", "CURRVAL", "LASTVAL", "SETVAL",
		"LAST_INSERT_ID", "CONNECTION_ID", "PG_BACKEND_PID",
		"TXID_CURRENT", "PG_CURRENT_XACT_ID",
		"VERSION", "DATABASE", "SCHEMA", "USER", "CURRENT_USER", "SESSION_USER",
		"SLEEP", "PG_SLEEP":
		return true
	default:
		return false
	}
}

// lookupDeterministicUF maps a known total deterministic SQL scalar function
// to its canonical uninterpreted function signature and dialect-accurate NULL semantics.
func lookupDeterministicUF(d dialect.Dialect, fnUpper string) (UFSpec, bool) {
	switch fnUpper {
	// String functions returning VARCHAR/TEXT
	case "LOWER", "LCASE":
		return UFSpec{CanonicalName: "lower", ReturnType: schema.TypeString, StrictNull: true}, true
	case "UPPER", "UCASE":
		return UFSpec{CanonicalName: "upper", ReturnType: schema.TypeString, StrictNull: true}, true
	case "TRIM", "BTRIM":
		return UFSpec{CanonicalName: "btrim", ReturnType: schema.TypeString, StrictNull: true}, true
	case "LTRIM":
		return UFSpec{CanonicalName: "ltrim", ReturnType: schema.TypeString, StrictNull: true}, true
	case "RTRIM":
		return UFSpec{CanonicalName: "rtrim", ReturnType: schema.TypeString, StrictNull: true}, true
	case "SUBSTRING", "SUBSTR":
		return UFSpec{CanonicalName: "substring", ReturnType: schema.TypeString, StrictNull: true}, true
	case "LEFT":
		return UFSpec{CanonicalName: "str_left", ReturnType: schema.TypeString, StrictNull: true}, true
	case "RIGHT":
		return UFSpec{CanonicalName: "str_right", ReturnType: schema.TypeString, StrictNull: true}, true
	case "REPLACE":
		return UFSpec{CanonicalName: "replace", ReturnType: schema.TypeString, StrictNull: true}, true
	case "TRANSLATE":
		return UFSpec{CanonicalName: "translate", ReturnType: schema.TypeString, StrictNull: true}, true
	case "REVERSE":
		return UFSpec{CanonicalName: "reverse", ReturnType: schema.TypeString, StrictNull: true}, true
	case "INITCAP":
		return UFSpec{CanonicalName: "initcap", ReturnType: schema.TypeString, StrictNull: true}, true
	case "LPAD", "RPAD", "REPEAT", "SPLIT_PART", "SUBSTRING_INDEX",
		"MD5", "SHA1", "SHA2", "ENCODE", "DECODE", "HEX", "UNHEX",
		"REGEXP_REPLACE", "REGEXP_SUBSTR", "TO_CHAR", "DATE_FORMAT",
		"QUOTE_LITERAL", "QUOTE_IDENT", "CHR", "SPACE":
		return UFSpec{CanonicalName: strings.ToLower(fnUpper), ReturnType: schema.TypeString, StrictNull: true}, true
	case "CHAR", "FORMAT":
		// MySQL CHAR skips NULLs; PG FORMAT only propagates the format string.
		return UFSpec{CanonicalName: strings.ToLower(fnUpper), ReturnType: schema.TypeString, StrictNull: d == dialect.MySQL && fnUpper == "FORMAT"}, true

	case "CONCAT":
		// PostgreSQL CONCAT ignores NULLs and never returns NULL;
		// MySQL CONCAT is strict (returns NULL if any argument is NULL).
		return UFSpec{
			CanonicalName: "concat",
			ReturnType:    schema.TypeString,
			StrictNull:    d == dialect.MySQL,
		}, true

	case "CONCAT_WS":
		// Separator NULL returns NULL, other NULL args are skipped.
		return UFSpec{CanonicalName: "concat_ws", ReturnType: schema.TypeString, StrictNull: false}, true

	// String functions returning INT
	case "LENGTH", "CHAR_LENGTH", "CHARACTER_LENGTH", "OCTET_LENGTH", "BIT_LENGTH",
		"STRPOS", "POSITION", "INSTR", "LOCATE", "ASCII":
		return UFSpec{CanonicalName: strings.ToLower(fnUpper), ReturnType: schema.TypeInt, StrictNull: true}, true

	// Pattern matching functions returning BOOL
	case "REGEXP_LIKE", "STARTS_WITH":
		return UFSpec{CanonicalName: strings.ToLower(fnUpper), ReturnType: schema.TypeBool, StrictNull: true}, true

	// Date / time deterministic functions
	case "DATE_TRUNC":
		return UFSpec{CanonicalName: "date_trunc", ReturnType: schema.TypeTimestamp, StrictNull: true}, true
	case "TIMEZONE", "CONVERT_TZ":
		return UFSpec{CanonicalName: strings.ToLower(fnUpper), ReturnType: schema.TypeTimestamp, StrictNull: true}, true
	case "DATE":
		return UFSpec{CanonicalName: "to_date_part", ReturnType: schema.TypeDate, StrictNull: true}, true
	case "TO_DATE", "MAKE_DATE", "LAST_DAY":
		return UFSpec{CanonicalName: strings.ToLower(fnUpper), ReturnType: schema.TypeDate, StrictNull: true}, true
	case "TO_TIMESTAMP", "MAKE_TIMESTAMP", "FROM_UNIXTIME", "STR_TO_DATE",
		"DATE_ADD", "DATE_SUB", "ADDDATE", "SUBDATE", "TIMESTAMPADD":
		return UFSpec{CanonicalName: strings.ToLower(fnUpper), ReturnType: schema.TypeTimestamp, StrictNull: true}, true
	case "EXTRACT", "DATE_PART":
		return UFSpec{CanonicalName: "date_part", ReturnType: schema.TypeFloat, StrictNull: true}, true
	case "YEAR", "MONTH", "DAY", "DAYOFMONTH", "DAYOFWEEK", "DAYOFYEAR",
		"WEEK", "WEEKDAY", "QUARTER", "HOUR", "MINUTE", "SECOND", "MICROSECOND",
		"UNIX_TIMESTAMP", "TIMESTAMPDIFF":
		return UFSpec{CanonicalName: strings.ToLower(fnUpper), ReturnType: schema.TypeInt, StrictNull: true}, true
	case "AGE":
		return UFSpec{CanonicalName: "age", ReturnType: schema.TypeString, StrictNull: true}, true

	// JSON / JSONB deterministic functions
	case "JSON_BUILD_OBJECT", "JSONB_BUILD_OBJECT", "JSON_BUILD_ARRAY", "JSONB_BUILD_ARRAY",
		"JSON_OBJECT", "JSON_ARRAY":
		// Constructors include SQL NULL values as JSON nulls. PG json_object
		// accepts text arrays and is not MySQL's variadic key/value function.
		return UFSpec{CanonicalName: strings.ToLower(fnUpper), ReturnType: schema.TypeString, StrictNull: d == dialect.Postgres && fnUpper == "JSON_OBJECT"}, true
	case "TO_JSON", "TO_JSONB",
		"JSON_EXTRACT", "JSON_EXTRACT_PATH", "JSON_EXTRACT_PATH_TEXT",
		"JSONB_EXTRACT_PATH", "JSONB_EXTRACT_PATH_TEXT",
		"JSON_UNQUOTE", "JSON_VALUE", "JSON_TYPE", "JSON_TYPEOF", "JSONB_TYPEOF",
		"JSON_KEYS", "JSON_SET", "JSON_REMOVE", "JSONB_SET", "JSONB_STRIP_NULLS":
		return UFSpec{CanonicalName: strings.ToLower(fnUpper), ReturnType: schema.TypeString, StrictNull: true}, true
	case "JSON_LENGTH", "JSON_ARRAY_LENGTH", "JSONB_ARRAY_LENGTH":
		return UFSpec{CanonicalName: strings.ToLower(fnUpper), ReturnType: schema.TypeInt, StrictNull: true}, true
	case "JSON_CONTAINS", "JSON_CONTAINS_PATH", "JSONB_EXISTS":
		return UFSpec{CanonicalName: strings.ToLower(fnUpper), ReturnType: schema.TypeBool, StrictNull: true}, true

	// Deterministic math functions
	case "FLOOR", "CEIL", "CEILING", "TRUNC", "TRUNCATE", "SIGN":
		return UFSpec{CanonicalName: strings.ToLower(fnUpper), ReturnType: schema.TypeFloat, StrictNull: true}, true
	case "POWER", "POW", "SQRT", "LN", "LOG", "LOG10", "EXP":
		return UFSpec{CanonicalName: strings.ToLower(fnUpper), ReturnType: schema.TypeFloat, StrictNull: true}, true
	case "GREATEST", "LEAST":
		// PG GREATEST/LEAST ignore NULLs unless all args are NULL; MySQL is strict.
		return UFSpec{
			CanonicalName: strings.ToLower(fnUpper),
			ReturnType:    schema.TypeFloat,
			StrictNull:    d == dialect.MySQL,
		}, true

	default:
		return UFSpec{}, false
	}
}

func recordUF(profile *QueryProfile, name string) {
	if !slices.Contains(profile.UninterpretedFuncs, name) {
		profile.UninterpretedFuncs = append(profile.UninterpretedFuncs, name)
	}
}
