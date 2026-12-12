package plan

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"strings"
	"time"

	pg "github.com/pganalyze/pg_query_go/v18"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
)

// Profile supplies the same logical parameters to both queries, even when
// named placeholders appear in a different order or more than once.
type Profile struct {
	Name   string           `json:"name"`
	Params map[string]Param `json:"params,omitempty"`
}

// Param keeps the original JSON number until its type is known. In particular,
// a BIGINT must never be rounded through float64. Explicit null is a value;
// an omitted value is a malformed profile.
type Param struct {
	Type  string          `json:"type"`
	Value json.RawMessage `json:"value"`
}

func (p Param) bind() (any, error) {
	b := bytes.TrimSpace(p.Value)
	if !json.Valid(b) {
		return nil, fmt.Errorf("missing or invalid value")
	}
	null := bytes.Equal(b, []byte("null"))
	switch strings.ToLower(p.Type) {
	case "int", "integer", "bigint":
		var n int64
		if json.Unmarshal(b, &n) != nil {
			return nil, fmt.Errorf("expected a signed 64-bit integer")
		}
		if !null {
			return n, nil
		}
	case "float", "double":
		var n float64
		if json.Unmarshal(b, &n) != nil || math.IsInf(n, 0) {
			return nil, fmt.Errorf("expected a finite number")
		}
		if !null {
			return n, nil
		}
	case "bool", "boolean":
		var v bool
		if json.Unmarshal(b, &v) != nil {
			return nil, fmt.Errorf("expected a boolean")
		}
		if !null {
			return v, nil
		}
	case "text", "string", "varchar", "date", "timestamp":
		var v string
		if json.Unmarshal(b, &v) != nil {
			return nil, fmt.Errorf("expected a string")
		}
		if null {
			return nil, nil
		}
		switch strings.ToLower(p.Type) {
		case "date":
			t, err := time.Parse(time.DateOnly, v)
			if err != nil {
				return nil, fmt.Errorf("expected YYYY-MM-DD")
			}
			return t, nil
		case "timestamp":
			t, err := time.Parse(time.RFC3339Nano, v)
			if err != nil {
				return nil, fmt.Errorf("expected an RFC3339 timestamp")
			}
			return t.UTC(), nil
		}
		return v, nil
	default:
		return nil, fmt.Errorf("unsupported parameter type %q", p.Type)
	}
	return nil, nil
}

type query struct {
	sql    string
	params []frontend.ParamMeta // wire order
}

func prepare(d dialect.Dialect, input string) (query, error) {
	if strings.TrimSpace(input) == "" || strings.ContainsRune(input, 0) {
		return query{}, fmt.Errorf("expected a nonempty query without NULs")
	}
	// MySQL may execute comment bodies or use hints to override session limits.
	if d == dialect.MySQL && (strings.Contains(input, "/*!") || strings.Contains(input, "/*+")) {
		return query{}, fmt.Errorf("executable comments and optimizer hints are not supported")
	}
	sql, meta := frontend.PreprocessParams(d, strings.TrimSpace(input))
	if d == dialect.Postgres {
		// PreprocessParams records generated $N but not native $N. Use the
		// dialect lexer so dollar-quoted literals and comments don't count.
		scan, err := pg.Scan(sql)
		if err != nil {
			return query{}, fmt.Errorf("invalid PostgreSQL query")
		}
		for _, tok := range scan.Tokens {
			if tok.Token != pg.Token_PARAM {
				continue
			}
			n, err := strconv.Atoi(sql[tok.Start+1 : tok.End])
			if err != nil || n < 1 || n > 65535 {
				return query{}, fmt.Errorf("invalid positional parameter")
			}
			if _, ok := meta[n]; !ok {
				meta[n] = frontend.ParamMeta{Index: n, Name: fmt.Sprintf("$%d", n), Nullable: true}
			}
		}
	}
	q := query{sql: sql, params: make([]frontend.ParamMeta, len(meta))}
	for index, param := range meta {
		if index < 1 || index > len(meta) {
			return query{}, fmt.Errorf("positional parameters must be contiguous starting at $1")
		}
		if param.IsArray {
			return query{}, fmt.Errorf("sqlc.slice requires expansion before comparing plans")
		}
		q.params[index-1] = param
	}
	return q, nil
}

func (q query) args(p Profile) ([]any, error) {
	args := make([]any, len(q.params))
	used := map[string]bool{}
	for i, m := range q.params {
		param, ok := p.Params[m.Name]
		if !ok {
			return nil, fmt.Errorf("missing parameter %q", m.Name)
		}
		value, err := param.bind()
		if err != nil {
			return nil, fmt.Errorf("parameter %q: %w", m.Name, err)
		}
		if value == nil && !m.Nullable {
			return nil, fmt.Errorf("non-null parameter %q received null", m.Name)
		}
		args[i], used[m.Name] = value, true
	}
	if len(used) != len(p.Params) {
		return nil, fmt.Errorf("profile contains unused parameters")
	}
	return args, nil
}
