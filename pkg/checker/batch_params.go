package checker

import (
	"fmt"
	"regexp"
	"strconv"
	"strings"

	"eql/pkg/dialect"
)

// Keep source offsets: parameter substitution must not touch strings, quoted
// identifiers or comments, or rescan SQL that was inserted by another binding.
type batchToken struct {
	start, end int
	text       string
	param      string
}

var (
	batchMacro  = regexp.MustCompile(`(?i)^sqlc\s*\.\s*(arg|narg|slice)\s*\(\s*(?:'([a-z_][a-z_0-9]*)'|"([a-z_][a-z_0-9]*)"|([a-z_][a-z_0-9]*))\s*\)`)
	dollarQuote = regexp.MustCompile(`^\$(?:[a-zA-Z_][a-zA-Z_0-9]*)?\$`)
	batchIdent  = regexp.MustCompile(`(?i)^[a-z_][a-z_0-9]*$`)
)

func isSQLIdentOrDigit(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_'
}

func batchTokens(d dialect.Dialect, sql string) ([]batchToken, error) {
	var tokens []batchToken
	position := 0
	for i := 0; i < len(sql); {
		start, c := i, sql[i]
		param := ""
		switch {
		case c <= ' ':
			i++
			continue
		case strings.HasPrefix(sql[i:], "--") || (d == dialect.MySQL && c == '#'):
			for i < len(sql) && sql[i] != '\n' && sql[i] != '\r' {
				i++
			}
			continue
		case strings.HasPrefix(sql[i:], "/*"):
			i += 2
			for depth := 1; depth > 0; {
				if i >= len(sql) {
					return nil, fmt.Errorf("unterminated block comment")
				}
				switch {
				case strings.HasPrefix(sql[i:], "*/"):
					depth--
					i += 2
				case d == dialect.Postgres && strings.HasPrefix(sql[i:], "/*"):
					depth++
					i += 2
				default:
					i++
				}
			}
			continue
		case c == '\'' || c == '"' || c == '`':
			escapes := d == dialect.MySQL || (c == '\'' && i > 0 && (sql[i-1] == 'e' || sql[i-1] == 'E') && (i == 1 || !isSQLIdentOrDigit(sql[i-2])))
			i++
			for {
				if i >= len(sql) {
					return nil, fmt.Errorf("unterminated quoted SQL token")
				}
				i++
				if escapes && sql[i-1] == '\\' {
					i++
				} else if sql[i-1] == c {
					if i >= len(sql) || sql[i] != c {
						break
					}
					i++
				}
			}
		case c == '$' && d == dialect.Postgres:
			if tag := dollarQuote.FindString(sql[i:]); tag != "" {
				i += len(tag)
				close := strings.Index(sql[i:], tag)
				if close < 0 {
					return nil, fmt.Errorf("unterminated dollar-quoted string")
				}
				i += close + len(tag)
			} else {
				i++
				for i < len(sql) && sql[i] >= '0' && sql[i] <= '9' {
					i++
				}
				if i > start+1 {
					param = sql[start:i]
				}
			}
		case c == '?' && d == dialect.MySQL:
			position++
			param = "?" + strconv.Itoa(position)
			i++
		case strings.HasPrefix(sql[i:], "::"):
			i += 2
		case (c == ':' || d == dialect.Postgres && c == '@') && i+1 < len(sql) && isSQLIdentOrDigit(sql[i+1]):
			i++
			for i < len(sql) && isSQLIdentOrDigit(sql[i]) {
				i++
			}
			param = ":" + strings.ToLower(sql[start+1:i])
		case isSQLIdentOrDigit(c) || c >= 128:
			if m := batchMacro.FindStringSubmatch(sql[i:]); m != nil {
				param = ":" + strings.ToLower(m[2]+m[3]+m[4])
				i += len(m[0])
			} else {
				for i < len(sql) && (isSQLIdentOrDigit(sql[i]) || sql[i] >= 128 || sql[i] == '$') {
					i++
				}
			}
		case strings.HasPrefix(sql[i:], "!=") || strings.HasPrefix(sql[i:], "<=") || strings.HasPrefix(sql[i:], ">="):
			i += 2
		default:
			i++
		}
		tokens = append(tokens, batchToken{start, i, sql[start:i], param})
	}
	return tokens, nil
}

// MySQL '?' means the first positional marker; '?N' selects the Nth (one-based).
// Macros and :name are addressed by name, never counted as positional markers.
func batchParamID(d dialect.Dialect, spec string) (string, error) {
	s := strings.TrimSpace(spec)
	if d == dialect.MySQL && len(s) > 1 && (s[0] == '?' || s[0] == '$') {
		if n, err := strconv.Atoi(s[1:]); err == nil && n > 0 {
			return "?" + strconv.Itoa(n), nil
		}
	}
	if batchIdent.MatchString(s) {
		return ":" + strings.ToLower(s), nil
	}
	tokens, err := batchTokens(d, s)
	if err != nil || len(tokens) != 1 || tokens[0].param == "" || tokens[0].text != s {
		return "", fmt.Errorf("invalid parameter selector %q", spec)
	}
	return tokens[0].param, nil
}

// Replace only a whole IN (<param>) or = ANY(<param>[::type[]]) predicate
// suffix. Leaving a declared key parameter symbolic would verify another query.
func batchFilter(tokens []batchToken, i int) (int, int, error) {
	if i >= 2 && i+1 < len(tokens) && tokens[i-1].text == "(" {
		if strings.EqualFold(tokens[i-2].text, "IN") && tokens[i+1].text == ")" {
			return i - 2, i + 1, nil
		}
		if i >= 3 && tokens[i-3].text == "=" && strings.EqualFold(tokens[i-2].text, "ANY") {
			j := i + 1
			if tokens[j].text == "::" {
				j++
				first := j
				for j < len(tokens) && (batchIdent.MatchString(tokens[j].text) || tokens[j].text == "." || strings.HasPrefix(tokens[j].text, `"`)) {
					j++
				}
				if j == first || j+1 >= len(tokens) || tokens[j].text != "[" || tokens[j+1].text != "]" {
					return 0, 0, fmt.Errorf("expected an array cast in ANY(%s)", tokens[i].text)
				}
				j += 2
			}
			if j < len(tokens) && tokens[j].text == ")" {
				return i - 3, j, nil
			}
		}
	}
	return 0, 0, fmt.Errorf("batch parameter %s must be used in IN (...) or = ANY(...)", tokens[i].text)
}

func bindBatchSQL(d dialect.Dialect, sql string, bindings map[string]string, filters bool) (string, error) {
	return bindBatchScope(d, sql, bindings, filters, "_eql_pos")
}

func bindBatchScope(d dialect.Dialect, sql string, bindings map[string]string, filters bool, prefix string) (string, error) {
	tokens, err := batchTokens(d, sql)
	if err != nil {
		return "", err
	}
	for len(tokens) > 0 && tokens[len(tokens)-1].text == ";" {
		tokens = tokens[:len(tokens)-1]
	}
	if len(tokens) == 0 {
		return "", fmt.Errorf("empty query")
	}
	var out strings.Builder
	prev, otherPos := 0, 0
	seen := make(map[string]bool)
	for i, tok := range tokens {
		if tok.text == ";" {
			return "", fmt.Errorf("multiple SQL statements are not supported")
		}
		if tok.param == "" {
			continue
		}
		start, end := tok.start, tok.end
		replacement, ok := bindings[tok.param]
		if ok {
			seen[tok.param] = true
			if filters {
				l, r, err := batchFilter(tokens, i)
				if err != nil {
					return "", err
				}
				start, end = tokens[l].start, tokens[r].end
				replacement = " IN (SELECT " + replacement + " FROM _eql_keys)"
			}
		} else if tok.text == "?" {
			// Keep shared non-parent arguments stable if a generated query uses
			// the same fragment more than once (e.g. chunk expansion).
			otherPos++
			replacement = fmt.Sprintf(":%s%d", prefix, otherPos)
		} else if strings.HasPrefix(tok.text, "@") {
			replacement = "sqlc.arg(" + tok.param[1:] + ")"
		} else if d == dialect.Postgres && strings.HasPrefix(tok.param, "$") && prefix != "_eql_pos" {
			replacement = ":" + prefix + tok.param[1:]
		} else {
			continue
		}
		out.WriteString(sql[prev:start])
		out.WriteString(replacement)
		prev = end
	}
	for id := range bindings {
		if !seen[id] {
			return "", fmt.Errorf("declared parameter %s was not found", id)
		}
	}
	out.WriteString(sql[prev:tokens[len(tokens)-1].end])
	return out.String(), nil
}
