package checker

import (
	"context"
	"strings"
	"unicode/utf8"

	"eql/pkg/dialect"
	"eql/pkg/schema"
	"eql/pkg/smt"
	"eql/pkg/validator"
)

// AttachExplanation runs after any live validation or minimization, so the
// fixture and the referenced row numbers describe the final counterexample.
func AttachExplanation(ce *smt.Counterexample, req Request, s *schema.Schema) {
	if ce == nil {
		return
	}
	ce.RefreshExplanation()
	ce.Fixture = &smt.ReplayFixture{
		Dialect: req.Dialect, DDL: req.DDL, Schema: s, Q1: req.Q1, Q2: req.Q2,
		Semantics: ce.Semantics, Tables: ce.Tables, Params: ce.Params, Bindings: ce.Bindings,
	}
	x := ce.Explanation
	x.Locations = nil
	for q, sql := range []string{req.Q1, req.Q2} {
		name := []string{"q1", "q2"}[q]
		x.Locations = append(x.Locations, clauseLocations(req.Dialect, sql, name, x.Classification)...)
	}
}

// FixtureValidator receives the entire input, including array and NULL
// parameters. A table-only validator cannot faithfully replay such a fixture.
type FixtureValidator interface {
	ValidateCandidate(context.Context, dialect.Dialect, string, *schema.Schema, string, string, *smt.Counterexample, bool) (validator.Outcome, error)
}

// Replay runs the two queries on exactly this fixture without invoking Z3.
func Replay(ctx context.Context, v FixtureValidator, f smt.ReplayFixture) (validator.Outcome, error) {
	ce := &smt.Counterexample{Semantics: f.Semantics, Tables: f.Tables, Params: f.Params, Bindings: f.Bindings}
	return v.ValidateCandidate(ctx, f.Dialect, f.DDL, f.Schema, f.Q1, f.Q2, ce, f.Semantics == "list")
}

// Locations are candidate clauses, not a claim that a particular token caused
// the mismatch. Preserve original positions (before parameter preprocessing).
func clauseLocations(d dialect.Dialect, sql, query, class string) []smt.ClauseLocation {
	clauses := " SELECT "
	switch class {
	case "multiplicity":
		clauses = " DISTINCT JOIN UNION INTERSECT EXCEPT GROUP "
	case "order":
		clauses = " ORDER "
	case "limit":
		clauses = " LIMIT OFFSET ORDER "
	case "outer_join", "missing_row", "extra_row", "null_semantics":
		clauses = " JOIN ON WHERE HAVING EXCEPT INTERSECT "
	case "aggregation":
		clauses = " SELECT GROUP HAVING "
	case "overflow", "runtime_error":
		clauses = " SELECT WHERE ON HAVING "
	}
	var out []smt.ClauseLocation
	var fallback []smt.ClauseLocation
	line, lineStart, scanned := 1, 0, 0
	for i := 0; i < len(sql); {
		end := skipSQLText(d, sql, i)
		if end > i {
			i = end
			continue
		}
		start := i
		for i < len(sql) && sqlWord(sql[i]) {
			i++
		}
		if start == i {
			i++
			continue
		}
		word := strings.ToUpper(sql[start:i])
		match := strings.Contains(clauses, " "+word+" ")
		if !match && word != "SELECT" {
			continue
		}
		for ; scanned < start; scanned++ {
			if sql[scanned] == '\n' {
				line++
				lineStart = scanned + 1
			}
		}
		if word == "ORDER" || word == "GROUP" {
			word += " BY"
		}
		loc := smt.ClauseLocation{Query: query, Clause: word, Line: line, Column: 1 + utf8.RuneCountInString(sql[lineStart:start])}
		if match {
			out = append(out, loc)
		} else {
			fallback = append(fallback, loc)
		}
	}
	if len(out) == 0 {
		return fallback
	}
	return out
}

func sqlWord(b byte) bool {
	return b >= 'a' && b <= 'z' || b >= 'A' && b <= 'Z' || b >= '0' && b <= '9' || b == '_' || b == '$' || b >= 128
}

// Skip comments, literals and quoted identifiers; do not point an optimizer at
// a keyword inside user data. This scanner is never used to rewrite or run SQL.
func skipSQLText(d dialect.Dialect, sql string, i int) int {
	c := sql[i]
	switch {
	case strings.HasPrefix(sql[i:], "--") || d == dialect.MySQL && c == '#':
		if n := strings.IndexByte(sql[i:], '\n'); n >= 0 {
			return i + n + 1
		}
		return len(sql)
	case strings.HasPrefix(sql[i:], "/*"):
		depth := 1
		for i += 2; i < len(sql) && depth > 0; {
			switch {
			case d == dialect.Postgres && strings.HasPrefix(sql[i:], "/*"):
				depth++
				i += 2
			case strings.HasPrefix(sql[i:], "*/"):
				depth--
				i += 2
			default:
				i++
			}
		}
		return i
	case c == '\'' || c == '"' || c == '`':
		esc := d == dialect.MySQL || c == '\'' && i > 0 && (sql[i-1] == 'e' || sql[i-1] == 'E')
		for i++; i < len(sql); i++ {
			if esc && sql[i] == '\\' {
				i++
			} else if sql[i] == c {
				if i+1 == len(sql) || sql[i+1] != c {
					return i + 1
				}
				i++
			}
		}
		return i
	case c == '$' && d == dialect.Postgres:
		j := i + 1
		for j < len(sql) && sqlWord(sql[j]) && sql[j] != '$' {
			j++
		}
		if j < len(sql) && sql[j] == '$' && (sql[i+1] < '0' || sql[i+1] > '9') {
			tag := sql[i : j+1]
			if n := strings.Index(sql[j+1:], tag); n >= 0 {
				return j + 1 + n + len(tag)
			}
		}
	}
	return i
}
