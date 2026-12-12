package frontend

import (
	"encoding/json"
	"slices"
	"strconv"
	"strings"

	pg_query "github.com/pganalyze/pg_query_go/v18"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

func jsonCall(name string, args ...ir.Expr) *ir.FuncExpr {
	return &ir.FuncExpr{Name: name, Args: args, Type: schema.TypeString, StrictNull: true}
}

func jsonString(s string) *ir.Literal {
	return &ir.Literal{Type: schema.TypeString, StrVal: s}
}

func jsonKey(arg ir.Expr) (string, bool) {
	lit, ok := arg.(*ir.Literal)
	if !ok || lit.IsNull || lit.Type != schema.TypeString {
		return "", false
	}
	return lit.StrVal, true
}

// JSONB key order is immaterial; duplicate keys retain the last value.
// Never reorder plain PostgreSQL JSON, where serialization is observable.
func jsonObject(args []ir.Expr) ir.Expr {
	if len(args)%2 != 0 {
		return nil
	}
	values := make(map[string]ir.Expr)
	var keys []string
	for i := 0; i < len(args); i += 2 {
		k, ok := jsonKey(args[i])
		if !ok {
			return nil
		}
		if _, exists := values[k]; !exists {
			keys = append(keys, k)
		}
		values[k] = args[i+1]
	}
	slices.Sort(keys)
	obj := &ir.FuncExpr{Name: "jsonb_build_object", Type: schema.TypeString}
	for _, k := range keys {
		obj.Args = append(obj.Args, jsonString(k), values[k])
	}
	return obj
}

func (l *pgLowerer) isJSONB(expr ir.Expr, sc *Scope) bool {
	switch x := expr.(type) {
	case *ir.FuncExpr:
		switch x.Name {
		case "to_jsonb", "jsonb_cast", "json_scalar", "jsonb_delete", "jsonb_build_object", "jsonb_build_array",
			"jsonb_set", "jsonb_extract_path", "jsonb_strip_nulls", "json_get", "json_path", "json_path_step":
			return true
		}
	case *ir.ColRef:
		t := l.rowTables[sc]
		return t != nil && x.OuterDepth == 0 && x.Index < len(t.Columns) &&
			strings.EqualFold(t.Columns[x.Index].RawType, "jsonb")
	}
	return false
}

func invalidJSONKeys(args []ir.Expr) bool {
	if len(args)%2 != 0 {
		return true
	}
	for i := 0; i < len(args); i += 2 {
		if k, ok := args[i].(*ir.Literal); ok && k.IsNull {
			return true
		}
	}
	return false
}

// Expand only a single base scan. A null-extended joined row is not the
// same thing as a non-null composite whose fields are all SQL NULL.
func (l *pgLowerer) jsonRow(n *pg_query.Node, sc *Scope) ir.Expr {
	t := l.rowTables[sc]
	ref := n.GetColumnRef()
	if t == nil || ref == nil || len(sc.Attrs) == 0 || len(t.Columns) != len(sc.Attrs) {
		return nil
	}
	parts := pgExtractStrings(ref.GetFields())
	if len(parts) != 1 || !strings.EqualFold(sc.Attrs[0].Table, parts[0]) ||
		!pgHasStar(ref) && !sc.ResolveColumn("", parts[0]).NotFound {
		return nil
	}
	var args []ir.Expr
	for i, a := range sc.Attrs {
		if !strings.EqualFold(a.Name, t.Columns[i].Name) {
			return nil
		}
		args = append(args, jsonString(t.Columns[i].Name),
			&ir.ColRef{Index: i, Table: a.Table, Name: a.Name, Type: a.Type, Collation: a.Collation})
	}
	return jsonObject(args)
}

func jsonDelete(doc, key ir.Expr) ir.Expr {
	k, literal := jsonKey(key)
	if obj, ok := doc.(*ir.FuncExpr); ok && obj.Name == "jsonb_build_object" && literal && len(obj.Args)%2 == 0 {
		var fields []ir.Expr
		for i := 0; i < len(obj.Args); i += 2 {
			name, known := jsonKey(obj.Args[i])
			if !known {
				return jsonCall("jsonb_delete", doc, key)
			}
			if name != k {
				fields = append(fields, obj.Args[i], obj.Args[i+1])
			}
		}
		return jsonObject(fields)
	}
	return jsonCall("jsonb_delete", doc, key)
}

// Restrict array-literal normalization to unambiguous components. A quoted,
// escaped, or NULL component must not be treated as an ordinary field.
func pgJSONPath(n *pg_query.Node) ([]ir.Expr, bool) {
	var path []ir.Expr
	if arr := n.GetAArrayExpr(); arr != nil {
		for _, a := range arr.GetElements() {
			s := a.GetAConst().GetSval()
			if s == nil {
				return nil, false
			}
			path = append(path, jsonString(s.GetSval()))
		}
		return path, len(path) > 0
	}
	s := n.GetAConst().GetSval().GetSval()
	if len(s) < 3 || s[0] != '{' || s[len(s)-1] != '}' {
		return nil, false
	}
	for _, k := range strings.Split(s[1:len(s)-1], ",") {
		if k == "" || strings.ContainsAny(k, "{}\"\\ \t\r\n") || strings.EqualFold(k, "null") {
			return nil, false
		}
		path = append(path, jsonString(k))
	}
	return path, true
}

func jsonPath(doc ir.Expr, path []ir.Expr, text bool) ir.Expr {
	for _, key := range path {
		// #> looks up text on objects but can treat numeric components
		// as indexes on arrays. -> '0' does not perform this conversion.
		name := "json_path_step"
		if s, ok := jsonKey(key); ok {
			if _, err := strconv.ParseInt(strings.TrimSpace(s), 10, 32); err != nil {
				name = "json_get"
			}
		}
		doc = jsonCall(name, doc, key)
	}
	if text {
		return jsonCall("json_text", doc)
	}
	return doc
}

func normalizeJSONCall(name string, args []ir.Expr) ir.Expr {
	switch name {
	case "jsonb_build_object":
		return jsonObject(args)
	case "json_extract_path", "jsonb_extract_path", "json_extract_path_text", "jsonb_extract_path_text":
		if len(args) > 1 {
			return jsonPath(args[0], args[1:], strings.HasSuffix(name, "_text"))
		}
	}
	return nil
}

func normalizeMySQLJSONCall(name string, args []ir.Expr) ir.Expr {
	if name == "json_object" {
		return jsonObject(args)
	}
	if name == "json_contains_path" && len(args) == 3 {
		mode, ok := jsonKey(args[1])
		if !ok || !strings.EqualFold(mode, "one") && !strings.EqualFold(mode, "all") {
			return nil
		}
		if path := normalizeMySQLJSONCall("json_extract", []ir.Expr{args[0], args[2]}); path != nil {
			return &ir.FuncExpr{Name: "mysql_has_path", Type: schema.TypeBool, Args: []ir.Expr{args[0], path}}
		}
		return nil
	}
	if name != "json_extract" || len(args) != 2 {
		return nil
	}
	s, ok := jsonKey(args[1])
	if !ok || !strings.HasPrefix(s, "$") || len(s) == 1 {
		return nil
	}
	doc := args[0]
	if literal := jsonLiteral(doc); literal != nil {
		doc = literal
	}
	for rest := s[1:]; rest != ""; {
		switch rest[0] {
		case '.':
			rest = rest[1:]
			end := strings.IndexAny(rest, ".[")
			if end < 0 {
				end = len(rest)
			}
			key := rest[:end]
			if key == "" || strings.ContainsAny(key, "*]\"\\ \t\r\n") {
				return nil
			}
			doc = jsonCall("json_get", doc, jsonString(key))
			rest = rest[end:]
		case '[':
			idx, tail, found := strings.Cut(rest[1:], "]")
			n, err := strconv.ParseUint(idx, 10, 32)
			if !found || err != nil {
				return nil
			}
			doc = jsonCall("mysql_json_index", doc, &ir.Literal{Type: schema.TypeInt, IntVal: int64(n)})
			rest = tail
		default:
			return nil
		}
	}
	return doc
}

func jsonLiteral(arg ir.Expr) ir.Expr {
	s, ok := jsonKey(arg)
	if !ok || !json.Valid([]byte(s)) {
		return nil
	}
	var v any
	dec := json.NewDecoder(strings.NewReader(s))
	dec.UseNumber()
	if dec.Decode(&v) != nil {
		return nil
	}
	value := jsonComponent(v)
	if value == nil {
		return nil
	}
	if _, scalar := value.(*ir.Literal); scalar {
		return jsonCall("json_scalar", value)
	}
	return value
}

func jsonComponent(v any) ir.Expr {
	switch x := v.(type) {
	case nil:
		return &ir.Literal{IsNull: true, Type: schema.TypeUnknown}
	case bool:
		return &ir.Literal{Type: schema.TypeBool, BoolVal: x}
	case string:
		return jsonString(x)
	case json.Number:
		if i, err := x.Int64(); err == nil {
			return &ir.Literal{Type: schema.TypeInt, IntVal: i}
		}
	case []any:
		arr := &ir.FuncExpr{Name: "jsonb_build_array", Type: schema.TypeString}
		for _, item := range x {
			c := jsonComponent(item)
			if c == nil {
				return nil
			}
			arr.Args = append(arr.Args, c)
		}
		return arr
	case map[string]any:
		var args []ir.Expr
		for k, item := range x {
			c := jsonComponent(item)
			if c == nil {
				return nil
			}
			args = append(args, jsonString(k), c)
		}
		return jsonObject(args)
	}
	return nil
}
