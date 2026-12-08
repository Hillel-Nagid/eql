package dialect

import (
	"fmt"
	"strings"
)

// Dialect identifies the target SQL engine variant.
type Dialect string

const (
	MySQL    Dialect = "mysql"
	Postgres Dialect = "postgres"
)

// Parse converts a string dialect identifier into a normalized Dialect.
func Parse(s string) (Dialect, error) {
	switch strings.ToLower(strings.TrimSpace(s)) {
	case "mysql", "mariadb":
		return MySQL, nil
	case "postgres", "postgresql", "psql", "pg":
		return Postgres, nil
	default:
		return "", fmt.Errorf("unsupported SQL dialect %q (supported: mysql, postgres)", s)
	}
}

// Valid reports whether d is a supported dialect.
func (d Dialect) Valid() bool {
	return d == MySQL || d == Postgres
}

// DefaultNullsFirst reports whether ORDER BY sorts NULLs before non-NULLs by default
// for the given direction in this dialect.
// MySQL treats NULL as the smallest value (NULLS FIRST on ASC, NULLS LAST on DESC).
// PostgreSQL treats NULL as the largest value (NULLS LAST on ASC, NULLS FIRST on DESC).
func (d Dialect) DefaultNullsFirst(desc bool) bool {
	switch d {
	case Postgres:
		return desc
	default: // MySQL
		return !desc
	}
}

// IntegerDivisionTruncates reports whether `int / int` performs truncating integer division.
// PostgreSQL truncates integer division toward zero; MySQL promotes `/` to decimal/float.
func (d Dialect) IntegerDivisionTruncates() bool {
	return d == Postgres
}

// CaseSensitiveStrings reports whether default string equality `=` is case-sensitive.
// PostgreSQL uses byte/locale-sensitive comparison by default; MySQL default collations
// (e.g. utf8mb4_0900_ai_ci) are case-insensitive.
func (d Dialect) CaseSensitiveStrings() bool {
	return d == Postgres
}
