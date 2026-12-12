package frontend

import (
	"strings"

	pg_query "github.com/pganalyze/pg_query_go/v18"

	"eql/pkg/dialect"
	"eql/pkg/ir"
	"eql/pkg/schema"
)

func collectionType(fn string) schema.DataType {
	switch ir.AggFunc(fn) {
	case ir.AggArray:
		return ir.TypeArray
	case ir.AggJSON:
		return ir.TypeJSON
	case ir.AggJSONB:
		return ir.TypeJSONB
	default:
		return schema.TypeUnknown
	}
}

// Text IDs in the scalar encoding preserve equality but not collation order.
func validCollectionOrder(keys []ir.OrderKey) bool {
	for _, k := range keys {
		switch k.Expr.ExprType() {
		case schema.TypeInt, schema.TypeFloat, schema.TypeDate, schema.TypeTimestamp:
		default:
			return false
		}
	}
	return len(keys) > 0
}

func (l *pgLowerer) lowerPGCollection(fn string, fc *pg_query.FuncCall, sc *Scope, allowAgg bool) ir.Expr {
	reject := func(reason string) ir.Expr {
		l.addBlocking(CodeUnsupportedAggregate, CategoryUnsupported, fn, reason, "")
		return nil
	}
	name := strings.Join(pgExtractStrings(fc.GetFuncname()), ".")
	if name != "" && name != strings.ToLower(fn) && name != "pg_catalog."+strings.ToLower(fn) {
		return reject("custom collection aggregates are not supported")
	}
	if !allowAgg || l.inAgg || len(fc.GetArgs()) != 1 || fc.GetAggDistinct() ||
		fc.GetAggWithinGroup() || fc.GetFuncVariadic() || fc.GetAggStar() {
		return reject("expected a single, non-DISTINCT aggregate argument in SELECT or HAVING")
	}
	l.inAgg = true
	defer func() { l.inAgg = false }()
	arg := l.lowerExpr(fc.GetArgs()[0], sc, false)
	if arg == nil {
		return nil
	}
	p, _ := arg.(*ir.ParamRef)
	if arg.ExprType() == schema.TypeUnknown || ir.IsCollection(arg.ExprType()) || p != nil && p.IsArray {
		return reject("ordered aggregates need a typed scalar argument")
	}
	agg := &ir.AggExpr{Func: ir.AggFunc(fn), Arg: arg, Type: collectionType(fn)}
	if filter := fc.GetAggFilter(); filter != nil {
		agg.Filter = l.lowerExpr(filter, sc, false)
		if agg.Filter == nil {
			return nil
		}
	}
	for _, node := range fc.GetAggOrder() {
		sb := node.GetSortBy()
		if sb == nil || sb.GetSortbyDir() == pg_query.SortByDir_SORTBY_USING {
			return reject("custom aggregate ordering is not supported")
		}
		ex := l.lowerExpr(sb.GetNode(), sc, false)
		if ex == nil {
			return nil
		}
		desc := sb.GetSortbyDir() == pg_query.SortByDir_SORTBY_DESC
		first := dialect.Postgres.DefaultNullsFirst(desc)
		switch sb.GetSortbyNulls() {
		case pg_query.SortByNulls_SORTBY_NULLS_FIRST:
			first = true
		case pg_query.SortByNulls_SORTBY_NULLS_LAST:
			first = false
		}
		agg.OrderBy = append(agg.OrderBy, ir.OrderKey{Expr: ex, Desc: desc, NullsFirst: first})
	}
	if !validCollectionOrder(agg.OrderBy) {
		return reject("ordered aggregates require explicit numeric or temporal ORDER BY keys")
	}
	return agg
}
