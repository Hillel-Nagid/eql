package validator

import (
	"encoding/json"
	"fmt"
	"slices"
	"strconv"
	"strings"

	pg "github.com/pganalyze/pg_query_go/v18"
	"github.com/pingcap/tidb/pkg/parser"
	"github.com/pingcap/tidb/pkg/parser/ast"
	"github.com/pingcap/tidb/pkg/parser/test_driver"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
)

// BoundQuery retains driver placeholders; parameter values never become SQL.
type BoundQuery struct {
	SQL  string
	Args []any

	mysqlTables []mysqlTable
}

type marker struct{ start, end, index int }

type mysqlTable struct {
	schema, name string
	mayBeCTE     bool
}

type mysqlVisitor struct {
	isolated bool
	markers  []marker
	tables   []mysqlTable
	ctes     []string
	err      error
}

func (v *mysqlVisitor) Enter(n ast.Node) (ast.Node, bool) {
	switch x := n.(type) {
	case *test_driver.ParamMarkerExpr:
		v.markers = append(v.markers, marker{x.Offset, x.Offset + 1, 0})
	case *ast.TableName:
		if v.isolated && x.Schema.O != "" {
			v.err = fmt.Errorf("qualified relation outside isolated database")
		}
		if !v.isolated {
			v.tables = append(v.tables, mysqlTable{schema: x.Schema.O, name: x.Name.O})
		}
	case *ast.CommonTableExpression:
		v.ctes = append(v.ctes, x.Name.L)
	case *ast.SelectStmt:
		if x.SelectIntoOpt != nil || x.LockInfo != nil {
			v.err = fmt.Errorf("SELECT INTO and locking reads are not supported")
		}
	case *ast.VariableExpr:
		v.err = fmt.Errorf("session variables are not supported")
	}
	return n, false
}

func (v *mysqlVisitor) Leave(n ast.Node) (ast.Node, bool) { return n, v.err == nil }

func mysqlMarkers(query string, isolated bool, result *BoundQuery) ([]marker, error) {
	if strings.Contains(query, "/*!") || strings.Contains(strings.ToUpper(query), "/*M!") {
		return nil, fmt.Errorf("executable comments are not supported")
	}
	stmts, warnings, err := parser.New().Parse(query, "", "")
	if err != nil {
		return nil, err
	}
	if len(warnings) > 0 {
		return nil, fmt.Errorf("cannot safely parse MySQL query: %v", warnings)
	}
	if len(stmts) != 1 {
		return nil, fmt.Errorf("expected one SELECT")
	}
	switch stmts[0].(type) {
	case *ast.SelectStmt, *ast.SetOprStmt:
	default:
		return nil, fmt.Errorf("expected a SELECT")
	}
	v := mysqlVisitor{isolated: isolated}
	stmts[0].Accept(&v)
	for i, t := range v.tables {
		v.tables[i].mayBeCTE = t.schema == "" && slices.Contains(v.ctes, strings.ToLower(t.name))
	}
	result.mysqlTables = v.tables
	slices.SortFunc(v.markers, func(a, b marker) int { return a.start - b.start })
	for i := range v.markers {
		v.markers[i].index = i + 1
	}
	return v.markers, v.err
}

func postgresMarkers(query string, isolated bool) ([]marker, error) {
	tree, err := pg.Parse(query, pg.ParseDefault)
	if err != nil {
		return nil, err
	}
	if len(tree.Stmts) != 1 || tree.Stmts[0].Stmt.GetSelectStmt() == nil {
		return nil, fmt.Errorf("expected one SELECT")
	}
	tokens, err := pg.Scan(query)
	if err != nil {
		return nil, err
	}
	var markers []marker
	for _, t := range tokens.Tokens {
		word := query[t.Start:t.End]
		switch strings.ToLower(word) {
		case "insert", "update", "delete", "merge", "into", "lock", "share", "set_config", "nextval", "setval":
			return nil, fmt.Errorf("unsupported non-read-only construct %q", word)
		}
		if t.Token == pg.Token_PARAM {
			idx, err := strconv.Atoi(word[1:])
			if err != nil || idx < 1 {
				return nil, fmt.Errorf("invalid placeholder %q", word)
			}
			markers = append(markers, marker{int(t.Start), int(t.End), idx})
		}
	}
	if isolated {
		// Includes nested relations in subqueries and CTEs.
		raw, err := pg.ParseToJSON(query, pg.ParseDefault)
		if err != nil || strings.Contains(raw, `"schemaname":`) {
			return nil, fmt.Errorf("cannot isolate schema-qualified query")
		}
	}
	return markers, nil
}

// BindPair uses the same canonical names and positional numbering as the
// frontend. Parser offsets (not textual replacements) handle strings, comments,
// repeated parameters, sparse PostgreSQL positions and sqlc.slice expansion.
func BindPair(d dialect.Dialect, q1, q2 string, params map[string]any, isolated bool) ([2]BoundQuery, error) {
	return BindPairMapped(d, q1, q2, params, nil, isolated)
}

// BindPairMapped remaps only parsed placeholders of the second query. A
// swapped binding must be applied simultaneously, not by rewriting the SQL.
func BindPairMapped(d dialect.Dialect, q1, q2 string, params map[string]any, bindings map[string]string, isolated bool) ([2]BoundQuery, error) {
	var pair [2]BoundQuery
	used := make(map[string]bool)
	remap := make(map[string]string)
	for i, q := range []string{q1, q2} {
		if i == 1 {
			for key, target := range bindings {
				local := strings.ToLower(strings.TrimPrefix(strings.TrimSpace(key), ":"))
				if _, exists := remap[local]; exists {
					return pair, fmt.Errorf("duplicate binding %q", key)
				}
				remap[local] = strings.ToLower(strings.TrimPrefix(strings.TrimSpace(target), ":"))
			}
		}
		b, err := bind(d, q, params, used, remap, isolated)
		if err != nil {
			return pair, fmt.Errorf("q%d: %w", i+1, err)
		}
		pair[i] = b
	}
	for name := range params {
		if !used[name] {
			return pair, fmt.Errorf("unused parameter %q", name)
		}
	}
	return pair, nil
}

func bind(d dialect.Dialect, q string, params map[string]any, used map[string]bool, remap map[string]string, isolated bool) (BoundQuery, error) {
	var result BoundQuery
	if !d.Valid() || strings.IndexByte(q, 0) >= 0 {
		return result, fmt.Errorf("invalid dialect or NUL in SQL")
	}
	query, meta := frontend.PreprocessParams(d, q)
	var markers []marker
	var err error
	if d == dialect.Postgres {
		markers, err = postgresMarkers(query, isolated)
	} else {
		markers, err = mysqlMarkers(query, isolated, &result)
		if err == nil && len(markers) != len(meta) {
			err = fmt.Errorf("ambiguous MySQL parameter positions")
		}
	}
	if err != nil {
		return result, err
	}
	var sql strings.Builder
	last := 0
	positions := make(map[int]string)
	mapped := make(map[string]bool)
	for _, m := range markers {
		if m.start < last || m.end > len(query) {
			return result, fmt.Errorf("invalid placeholder position")
		}
		sql.WriteString(query[last:m.start])
		last = m.end
		if placeholder, ok := positions[m.index]; ok {
			sql.WriteString(placeholder)
			continue
		}
		p, named := meta[m.index]
		if !named {
			p.Name = "$" + strconv.Itoa(m.index)
			p.Nullable = true
		}
		if target, ok := remap[p.Name]; ok {
			mapped[p.Name] = true
			p.Name = target
		}
		value, ok := params[p.Name]
		if !ok || (!p.Nullable && value == nil) {
			return result, fmt.Errorf("missing or invalid parameter %q", p.Name)
		}
		used[p.Name] = true
		items := []any{value}
		if p.IsArray {
			items, ok = value.([]any)
			if !ok {
				return result, fmt.Errorf("expected slice for %q", p.Name)
			}
		}
		if len(result.Args)+len(items) > 65535 {
			return result, fmt.Errorf("parameter limit exceeded")
		}
		parts := make([]string, len(items))
		for i, item := range items {
			arg, err := driverArgument(d, item)
			if err != nil {
				return result, fmt.Errorf("%s: %w", p.Name, err)
			}
			result.Args = append(result.Args, arg)
			parts[i] = "?"
			if d == dialect.Postgres {
				parts[i] = "$" + strconv.Itoa(len(result.Args))
			}
		}
		placeholder := strings.Join(parts, ", ")
		if len(items) == 0 {
			// sqlc emits NULL for an empty slice; do not render illegal IN ().
			placeholder = "NULL"
		}
		positions[m.index] = placeholder
		sql.WriteString(placeholder)
	}
	sql.WriteString(query[last:])
	if len(mapped) != len(remap) {
		return result, fmt.Errorf("unused rewrite binding")
	}
	result.SQL = sql.String()
	return result, nil
}

func driverArgument(d dialect.Dialect, v any) (any, error) {
	switch x := v.(type) {
	case nil, int, int64, bool, float64, string, []byte:
		return x, nil
	case json.Number:
		if n, err := x.Int64(); err == nil {
			return n, nil
		}
		if d == dialect.Postgres {
			return x.String(), nil // let the server parse the exact numeric
		}
		return nil, fmt.Errorf("use an explicit cast and string for non-int64 numbers")
	case []any:
		if d != dialect.Postgres {
			return nil, fmt.Errorf("arrays require sqlc.slice in MySQL")
		}
		// PostgreSQL text array input is a single bound value. Quote every
		// non-null element, including the string "NULL" and empty strings.
		parts := make([]string, len(x))
		escape := strings.NewReplacer(`\`, `\\`, `"`, `\"`)
		for i, a := range x {
			switch a.(type) {
			case nil:
				parts[i] = "NULL"
			case int, int64, bool, float64, json.Number, string:
				parts[i] = `"` + escape.Replace(fmt.Sprint(a)) + `"`
			default:
				return nil, fmt.Errorf("unsupported array element %T", a)
			}
		}
		return "{" + strings.Join(parts, ",") + "}", nil
	default:
		return nil, fmt.Errorf("unsupported parameter type %T", v)
	}
}
