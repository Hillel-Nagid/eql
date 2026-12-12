package smt

import (
	"strconv"
	"strings"

	"eql/pkg/dialect"
	"eql/pkg/ir"
	"eql/pkg/schema"
)

// A JSON value can be a JSON null even when the SQL value is not NULL.
// Keep the shape of constructed values for exact field/index projection.
// An unknown document uses shared deterministic presence/value functions.
type jsonShape struct {
	kind string
	args []SymVal
}

func (e *encoder) jsonTerm(name string, result Sort, args ...Term) Term {
	sorts := make([]Sort, len(args))
	for i, arg := range args {
		sorts[i] = arg.Sort
		name += "_" + string(arg.Sort)
	}
	e.sc.DeclareFun(name, sorts, result)
	return ApplyFun(name, result, args...)
}

func (e *encoder) jsonNull() Term { return e.jsonTerm("json_null", SortInt) }

func (e *encoder) jsonField(v SymVal) SymVal {
	if v.json != nil {
		v.Val = Ite(v.IsNull, e.jsonNull(), v.Val)
		v.IsNull, v.Type = False, schema.TypeString
		return v
	}
	value := e.jsonTerm("json_scalar_"+sanitizeSMT(string(v.Type)), SortInt, v.Val)
	if v.Type != schema.TypeUnknown {
		e.sc.Assert(Neq(value, e.jsonNull()))
	}
	return SymVal{
		Type: schema.TypeString, IsNull: False,
		Val:  Ite(v.IsNull, e.jsonNull(), value),
		json: &jsonShape{kind: "scalar", args: []SymVal{v}},
	}
}

func (e *encoder) jsonText(v SymVal) SymVal {
	isNull := Eq(v.Val, e.jsonNull())
	text := e.jsonTerm("json_text", SortInt, v.Val)
	if v.json != nil && v.json.kind == "scalar" {
		s := v.json.args[0]
		switch s.Type {
		case schema.TypeString:
			text = s.Val
		case schema.TypeBool:
			text = Ite(s.Val, IntLit(e.internString("true")), IntLit(e.internString("false")))
		case schema.TypeInt:
			raw := s.Val.Raw
			if strings.HasPrefix(raw, "(- ") {
				raw = "-" + strings.TrimSuffix(raw[3:], ")")
			}
			if _, err := strconv.ParseInt(raw, 10, 64); err == nil {
				text = IntLit(e.internString(raw))
			}
		}
	}
	out := SymVal{Type: schema.TypeString, IsNull: v.IsNull, Val: text}
	if e.req.Dialect == dialect.MySQL {
		// JSON_UNQUOTE(JSON null) returns the characters "null".
		out.Val = Ite(isNull, IntLit(e.internString("null")), text)
		out.Collation, out.CaseSensitive, out.ExplicitCase = "utf8mb4_bin", true, true
	} else {
		out.IsNull = Or(out.IsNull, isNull)
	}
	return out
}

func (e *encoder) jsonKind(doc SymVal) Term {
	kind := e.jsonTerm("json_kind", SortInt, doc.Val)
	if doc.json != nil {
		switch doc.json.kind {
		case "array", "object":
			return IntLit(e.internString(doc.json.kind))
		}
	}
	null := IntLit(e.internString("null"))
	e.sc.Assert(Eq(Eq(kind, null), Eq(doc.Val, e.jsonNull())))
	return kind
}

func (e *encoder) jsonHas(doc, key SymVal) Term {
	if doc.json != nil && doc.json.kind == "object" {
		var terms []Term
		for i := 0; i < len(doc.json.args); i += 2 {
			terms = append(terms, Eq(key.Val, doc.json.args[i].Val))
		}
		return Or(terms...)
	}
	return e.jsonTerm("json_has", SortBool, doc.Val, key.Val)
}

func (e *encoder) jsonLookup(doc, key SymVal, lit *ir.Literal, path bool) SymVal {
	missing := nullValOfType(schema.TypeString)
	missing.json = &jsonShape{}
	if key.IsNull == True || doc.IsNull == True {
		return missing
	}
	if doc.json != nil && lit != nil {
		args := doc.json.args
		switch doc.json.kind {
		case "object":
			for i := len(args) - 2; i >= 0; i -= 2 {
				if lit.Type == schema.TypeString && args[i].Val == key.Val {
					return e.jsonField(args[i+1])
				}
			}
			return missing
		case "array":
			idx := lit.IntVal
			if path {
				var err error
				idx, err = strconv.ParseInt(strings.TrimLeft(lit.StrVal, " \t\n\r"), 10, 32)
				if err != nil {
					return missing
				}
			} else if lit.Type != schema.TypeInt {
				return missing
			}
			if idx < 0 {
				idx += int64(len(args))
			}
			if idx < 0 || idx >= int64(len(args)) {
				return missing
			}
			return e.jsonField(args[idx])
		case "scalar":
			if lit.Type == schema.TypeString && !path && args[0].Type != schema.TypeUnknown {
				return missing
			}
		}
	}
	// PostgreSQL ? also matches a string in a top-level array. For a
	// text-key lookup, existence alone therefore does not imply success.
	mode := "key"
	if path {
		mode = "path"
	} else if key.Type != schema.TypeString {
		mode = "index"
	}
	var present Term
	if mode == "key" {
		object := Eq(e.jsonKind(doc), IntLit(e.internString("object")))
		present = And(object, e.jsonHas(doc, key))
	} else {
		present = e.jsonTerm("json_present_"+mode, SortBool, doc.Val, key.Val)
	}
	return SymVal{
		Type: schema.TypeString, json: &jsonShape{},
		IsNull: Or(doc.IsNull, key.IsNull, Not(present)),
		Val:    e.sc.Bind("json", e.jsonTerm("json_lookup_"+mode, SortInt, doc.Val, key.Val)),
	}
}

func (e *encoder) jsonFunction(fn *ir.FuncExpr, args []SymVal) (SymVal, bool) {
	switch fn.Name {
	case "jsonb_cast", "jsonb_delete", "jsonb_set", "jsonb_strip_nulls",
		"json_set", "json_remove", "json_extract", "json_path", "json_keys", "to_json":
		v := e.opaqueFunction(fn, args)
		v.json = &jsonShape{}
		return v, true
	case "mysql_has_path":
		if len(args) == 2 {
			return SymVal{Type: schema.TypeBool, IsNull: args[0].IsNull, Val: Not(args[1].IsNull)}, true
		}
	case "mysql_json_index":
		if len(args) == 2 && len(fn.Args) == 2 {
			lit, _ := fn.Args[1].(*ir.Literal)
			// MySQL treats a non-array as a single-element array for [0].
			if lit != nil && lit.IntVal == 0 && args[0].json != nil {
				switch args[0].json.kind {
				case "object", "scalar":
					return args[0], true
				}
			}
			return e.jsonLookup(args[0], args[1], lit, false), true
		}
	case "json_scalar", "to_jsonb":
		if len(args) == 1 {
			v := e.jsonField(args[0])
			if fn.Name == "to_jsonb" {
				v.IsNull = args[0].IsNull
			}
			return v, true
		}
	case "jsonb_build_object", "json_build_object", "json_object",
		"jsonb_build_array", "json_build_array", "json_array":
		kind := "array"
		if strings.HasSuffix(fn.Name, "object") {
			kind = "object"
			if len(args)%2 != 0 || len(args) != len(fn.Args) || fn.StrictNull {
				break
			}
			for i := 0; i < len(args); i += 2 {
				k, ok := fn.Args[i].(*ir.Literal)
				if !ok || k.IsNull || k.Type != schema.TypeString {
					return SymVal{}, false
				}
			}
		}
		v := e.opaqueFunction(fn, args)
		v.json = &jsonShape{kind: kind, args: args}
		e.sc.Assert(Neq(v.Val, e.jsonNull()))
		return v, true
	case "json_get", "json_get_text", "json_path_step":
		if len(args) == 2 && len(fn.Args) == 2 {
			lit, _ := fn.Args[1].(*ir.Literal)
			node := e.jsonLookup(args[0], args[1], lit, fn.Name == "json_path_step")
			if fn.Name == "json_get_text" {
				node = e.jsonText(node)
			}
			return node, true
		}
	case "json_text", "json_unquote":
		if len(args) == 1 && (fn.Name == "json_text" || args[0].json != nil) {
			return e.jsonText(args[0]), true
		}
	case "json_has_key", "jsonb_exists":
		if len(args) == 2 {
			return SymVal{Type: schema.TypeBool, IsNull: Or(args[0].IsNull, args[1].IsNull), Val: e.jsonHas(args[0], args[1])}, true
		}
	case "json_typeof", "jsonb_typeof":
		if len(args) == 1 {
			return SymVal{Type: schema.TypeString, IsNull: args[0].IsNull, Val: e.jsonKind(args[0])}, true
		}
	}
	return SymVal{}, false
}
