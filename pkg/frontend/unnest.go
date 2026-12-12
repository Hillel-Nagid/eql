package frontend

import (
	"strings"

	pg_query "github.com/pganalyze/pg_query_go/v18"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

func isPGArrayConstructor(node *pg_query.Node) bool {
	return node.GetAArrayExpr() != nil || node.GetTypeCast().GetArg().GetAArrayExpr() != nil
}

func (l *pgLowerer) lowerPGUnnest(rf *pg_query.RangeFunction, sc *Scope) ir.Query {
	reject := func(reason string) ir.Query {
		l.addBlocking(CodeSetReturningFunc, CategoryUnsupported, "FROM FUNCTION", reason,
			"use UNNEST(ARRAY[...]) or UNNEST($1::int[]) [WITH ORDINALITY] AS u(value, ord)")
		return nil
	}
	if rf.GetIsRowsfrom() || len(rf.GetFunctions()) != 1 || len(rf.GetColdeflist()) != 0 {
		return reject("ROWS FROM and table function column definitions are not supported")
	}
	// The raw parser stores (function call, optional column definitions) pairs.
	items := rf.GetFunctions()[0].GetList().GetItems()
	if len(items) == 0 {
		return reject("expected a function call")
	}
	fc := items[0].GetFuncCall()
	name := strings.Join(pgExtractStrings(fc.GetFuncname()), ".")
	if (name != "unnest" && name != "pg_catalog.unnest") || len(fc.GetArgs()) == 0 ||
		fc.GetOver() != nil || fc.GetAggFilter() != nil || fc.GetAggDistinct() ||
		len(fc.GetAggOrder()) != 0 || fc.GetFuncVariadic() || (len(fc.GetArgs()) > 1 && name != "unnest") {
		return reject("only plain UNNEST calls are supported as PostgreSQL FROM functions")
	}

	alias := strings.ToLower(rf.GetAlias().GetAliasname())
	if alias == "" {
		alias = "unnest"
	}
	out := &ir.ArrayScan{Ordinality: rf.GetOrdinality()}
	for _, arg := range fc.GetArgs() {
		input, attr, ok := l.lowerPGArrayInput(arg, sc.Child())
		if !ok {
			return reject("UNNEST needs one-dimensional, consistently typed ARRAY constructors or explicitly typed array parameters")
		}
		attr.Table, attr.Name = alias, "unnest"
		if len(fc.GetArgs()) == 1 {
			attr.Name = alias
		}
		out.Inputs = append(out.Inputs, input)
		out.Attrs = append(out.Attrs, attr)
	}
	if out.Ordinality {
		out.Attrs = append(out.Attrs, ir.Attr{Table: alias, Name: "ordinality", Type: schema.TypeInt, BitWidth: 64})
	}
	aliases := pgExtractStrings(rf.GetAlias().GetColnames())
	if len(aliases) > len(out.Attrs) {
		return reject("too many column aliases for UNNEST")
	}
	for i, col := range aliases {
		out.Attrs[i].Name = strings.ToLower(col)
	}
	return out
}

func (l *pgLowerer) lowerPGArrayInput(arg *pg_query.Node, sc *Scope) (ir.ArrayInput, ir.Attr, bool) {
	var input ir.ArrayInput
	attr := ir.Attr{Type: schema.TypeUnknown, Nullable: true}
	if cast := arg.GetTypeCast(); cast != nil {
		tn := cast.GetTypeName()
		if len(tn.GetArrayBounds()) != 1 || len(tn.GetTypmods()) != 0 {
			return input, attr, false
		}
		raw := pgExtractTypeName(tn)
		attr.Type = schema.NormalizeSQLType(raw)
		if attr.Type == schema.TypeUnknown {
			return input, attr, false
		}
		attr.BitWidth, _, _ = schema.ParseNumericSpec(raw)
		arg = cast.GetArg()
		if arg.GetAConst().GetIsnull() {
			return input, attr, true // a NULL array produces zero rows
		}
		if p := arg.GetParamRef(); p != nil {
			input.Param = l.makePGParamRef(int(p.GetNumber()))
			input.Param.Type, input.Param.BitWidth, input.Param.IsArray = attr.Type, attr.BitWidth, true
			return input, attr, true
		}
	}
	arr := arg.GetAArrayExpr()
	if arr == nil || (len(arr.GetElements()) == 0 && attr.Type == schema.TypeUnknown) {
		return input, attr, false
	}
	for _, node := range arr.GetElements() {
		if len(node.GetTypeCast().GetTypeName().GetArrayBounds()) != 0 {
			return input, attr, false
		}
		el := l.lowerExpr(node, sc, false)
		if el == nil {
			return input, attr, false
		}
		// An untyped quoted ARRAY element defaults to text, even if its
		// spelling happens to look like a date.
		if s := node.GetAConst().GetSval(); s != nil {
			el = &ir.Literal{Type: schema.TypeString, StrVal: s.GetSval()}
		}
		if p, ok := el.(*ir.ParamRef); ok && p.IsArray {
			return input, attr, false
		}
		if attr.Type == schema.TypeUnknown {
			attr.Type = el.ExprType()
		}
		if el.ExprType() != schema.TypeUnknown && el.ExprType() != attr.Type {
			return input, attr, false
		}
		input.Elements = append(input.Elements, el)
	}
	if attr.Type == schema.TypeUnknown {
		attr.Type = schema.TypeString // e.g. ARRAY[NULL, NULL]
	}
	for _, el := range input.Elements {
		if p, ok := el.(*ir.ParamRef); ok {
			p.Type = attr.Type
		}
	}
	return input, attr, true
}
