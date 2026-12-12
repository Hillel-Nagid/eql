package frontend

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	pg_query "github.com/pganalyze/pg_query_go/v18"

	"eql/pkg/dialect"
	"eql/pkg/ir"
	"eql/pkg/schema"
)

type pgLowerer struct {
	queryID      string
	schema       *schema.Schema
	symbolicNow  bool
	profile      QueryProfile
	issues       []Issue
	inAgg        bool
	namedWindows map[string]*pg_query.WindowDef
	paramMeta    map[int]ParamMeta
	params       []*ir.ParamRef
	rowTables    map[*Scope]*schema.Table
}

func analyzePostgres(queryID, sql string, s *schema.Schema, opts AnalyzeOptions) *SingleAnalysis {
	l := &pgLowerer{
		queryID:     queryID,
		schema:      s,
		symbolicNow: opts.SymbolicNow,
	}
	trimmed := strings.TrimSpace(sql)
	if trimmed == "" {
		l.addBlocking(CodeEmptyQuery, CategorySyntax, "", "empty SQL query", "provide a valid PostgreSQL 18 SELECT query")
		return l.finish(nil)
	}

	rewritten, pmeta := PreprocessParams(dialect.Postgres, trimmed)
	l.paramMeta = pmeta

	res, err := pg_query.Parse(rewritten, pg_query.ParseDefault)
	if err != nil {
		l.addBlocking(CodeSyntaxError, CategorySyntax, "postgres18_syntax",
			fmt.Sprintf("PostgreSQL 18 syntax error: %s", err.Error()),
			"fix the PostgreSQL syntax error before retrying equivalence verification")
		return l.finish(nil)
	}
	if len(res.Stmts) == 0 {
		l.addBlocking(CodeEmptyQuery, CategorySyntax, "", "no SQL statement found", "provide a PostgreSQL SELECT query")
		return l.finish(nil)
	}
	if len(res.Stmts) > 1 {
		l.addBlocking(CodeMultipleStatements, CategorySyntax, "multi_statement",
			fmt.Sprintf("expected a single SELECT statement, got %d statements", len(res.Stmts)),
			"pass exactly one read-only SELECT query per input")
		return l.finish(nil)
	}
	sel := res.Stmts[0].GetStmt().GetSelectStmt()
	if sel == nil {
		l.addBlocking(CodeNonQueryStatement, CategorySyntax, "non_select",
			"only read-only SELECT / set-operation queries are supported for equivalence checking",
			"provide a SELECT query (DML/DDL statements including INSERT/UPDATE/DELETE/MERGE are rejected for safety)")
		return l.finish(nil)
	}

	rootScope := NewRootScope(s)
	q := l.lowerSelect(sel, rootScope)
	if q != nil {
		l.profile.OutputColumns = len(q.OutputAttrs())
		l.profile.HasOrderBy = ir.HasTopLevelOrder(q)
		l.profile.HasLimit = ir.HasTopLevelLimit(q)
	}
	return l.finish(q)
}

func (l *pgLowerer) finish(q ir.Query) *SingleAnalysis {
	return &SingleAnalysis{
		QueryID:    l.queryID,
		IR:         q,
		Profile:    l.profile,
		Issues:     l.issues,
		Parameters: parameters(l.params),
	}
}

func (l *pgLowerer) addBlocking(code DiagnosticCode, cat Category, feature, msg, hint string) {
	l.issues = append(l.issues, Issue{
		Code:     code,
		Severity: SeverityBlocking,
		Category: cat,
		Query:    l.queryID,
		Feature:  feature,
		Message:  msg,
		Hint:     hint,
	})
}

func (l *pgLowerer) hasBlocking() bool {
	for _, iss := range l.issues {
		if iss.Severity == SeverityBlocking {
			return true
		}
	}
	return false
}

func (l *pgLowerer) recordTable(name string) {
	lower := strings.ToLower(name)
	if !slices.Contains(l.profile.TablesReferenced, lower) {
		l.profile.TablesReferenced = append(l.profile.TablesReferenced, lower)
	}
}

func (l *pgLowerer) lowerWithClause(wc *pg_query.WithClause, sc *Scope) ([]ir.CTE, *Scope) {
	if wc == nil {
		return nil, sc
	}
	l.profile.HasCTEs = true
	if wc.GetRecursive() {
		l.addBlocking(CodeRecursiveCTE, CategoryUnsupported, "WITH RECURSIVE",
			"recursive CTEs are not supported by bounded VeriEQL encoding",
			"verify recursive queries via fixed-depth unrolling or DB-level testing")
		return nil, sc
	}
	nextScope := sc.Child()

	var ctes []ir.CTE
	for _, cn := range wc.GetCtes() {
		cte := cn.GetCommonTableExpr()
		if cte == nil {
			continue
		}
		if cte.GetSearchClause() != nil || cte.GetCycleClause() != nil {
			l.addBlocking(CodeRecursiveCTE, CategoryUnsupported, "SEARCH/CYCLE",
				"CTE SEARCH/CYCLE clauses are not supported", "")
			return nil, sc
		}
		subSel := cte.GetCtequery().GetSelectStmt()
		if subSel == nil {
			l.addBlocking(CodeNonQueryStatement, CategoryUnsupported, "DATA_MODIFYING_CTE",
				fmt.Sprintf("CTE %q must be a read-only SELECT query (data-modifying CTEs are rejected)", cte.GetCtename()),
				"remove INSERT/UPDATE/DELETE from CTEs")
			return nil, sc
		}
		subQ := l.lowerSelect(subSel, nextScope)
		if subQ == nil {
			return nil, sc
		}
		cteName := strings.ToLower(cte.GetCtename())
		attrs := make([]ir.Attr, len(subQ.OutputAttrs()))
		copy(attrs, subQ.OutputAttrs())
		aliasCols := pgExtractStrings(cte.GetAliascolnames())
		if len(aliasCols) > 0 {
			if len(aliasCols) != len(attrs) {
				l.addBlocking(CodeColumnCountMismatch, CategorySchema, "CTE",
					fmt.Sprintf("CTE %q specifies %d column aliases but returns %d columns",
						cte.GetCtename(), len(aliasCols), len(attrs)), "")
				return nil, sc
			}
			for i, col := range aliasCols {
				attrs[i].Name = strings.ToLower(col)
				attrs[i].Label = col
			}
		}
		for i := range attrs {
			attrs[i].Table = cteName
		}
		nextScope.CTEs[cteName] = attrs
		ctes = append(ctes, ir.CTE{Name: cteName, Query: subQ})
	}
	return ctes, nextScope
}

func (l *pgLowerer) lowerSelect(st *pg_query.SelectStmt, parentScope *Scope) ir.Query {
	ctes, baseScope := l.lowerWithClause(st.GetWithClause(), parentScope)
	if l.hasBlocking() {
		return nil
	}

	if len(st.GetLockingClause()) > 0 {
		l.addBlocking(CodeLockingClause, CategoryUnsupported, "FOR UPDATE / FOR SHARE",
			"row-locking clauses (FOR UPDATE / FOR SHARE / FOR KEY SHARE) are not supported",
			"remove locking clauses when verifying logical query equivalence")
		return nil
	}
	if st.GetIntoClause() != nil {
		l.addBlocking(CodeSelectInto, CategoryUnsupported, "SELECT INTO",
			"SELECT ... INTO is not supported",
			"remove the INTO clause to verify the underlying SELECT query")
		return nil
	}
	prevWin := l.namedWindows
	defer func() { l.namedWindows = prevWin }()
	if len(st.GetWindowClause()) > 0 {
		l.namedWindows = make(map[string]*pg_query.WindowDef, len(st.GetWindowClause()))
		for _, wn := range st.GetWindowClause() {
			if wd := wn.GetWindowDef(); wd != nil && wd.GetName() != "" {
				name := wd.GetName()
				if l.namedWindows[name] != nil {
					l.addBlocking(CodeSyntaxError, CategorySchema, "WINDOW", fmt.Sprintf("duplicate window %q", name), "")
					return nil
				}
				resolved := l.resolveWindow(wd, true)
				if resolved == nil {
					return nil
				}
				l.namedWindows[name] = resolved
			}
		}
	} else {
		l.namedWindows = nil
	}

	// Handle Set Operations (UNION / INTERSECT / EXCEPT).
	if st.GetOp() != pg_query.SetOperation_SETOP_NONE && st.GetOp() != pg_query.SetOperation_SET_OPERATION_UNDEFINED {
		l.profile.HasSetOps = true
		leftQ := l.lowerSelect(st.GetLarg(), baseScope)
		rightQ := l.lowerSelect(st.GetRarg(), baseScope)
		if leftQ == nil || rightQ == nil {
			return nil
		}
		var op ir.SetOpType
		switch st.GetOp() {
		case pg_query.SetOperation_SETOP_UNION:
			if st.GetAll() {
				op = ir.SetUnionAll
			} else {
				op = ir.SetUnion
			}
		case pg_query.SetOperation_SETOP_INTERSECT:
			if st.GetAll() {
				op = ir.SetIntersectAll
			} else {
				op = ir.SetIntersect
			}
		case pg_query.SetOperation_SETOP_EXCEPT:
			if st.GetAll() {
				op = ir.SetExceptAll
			} else {
				op = ir.SetExcept
			}
		default:
			l.addBlocking(CodeUnsupportedOperator, CategoryUnsupported, "SET_OP", "unknown set operator", "")
			return nil
		}
		return l.finishCompound(st, baseScope, ctes, makeSetOp(l, op, leftQ, rightQ))
	}

	// Handle inline VALUES (...).
	if len(st.GetValuesLists()) > 0 {
		sc := baseScope.Child()
		sc.Attrs = []ir.Attr{} // VALUES expressions evaluate over a zero-column tuple.
		return l.finishCompound(st, baseScope, ctes, l.lowerValues(st.GetValuesLists(), sc))
	}

	// Plain DISTINCT has one empty node; DISTINCT ON lists its key expressions.
	distinct := st.GetDistinctClause()
	isDistinct := len(distinct) == 1 && distinct[0].GetNode() == nil

	sc := baseScope.Child()
	var fromQ ir.Query
	if len(st.GetFromClause()) == 0 {
		// SELECT without FROM evaluates against a single 0-column row.
		fromQ = &ir.Values{Rows: [][]ir.Expr{{}}, Attrs: []ir.Attr{}}
	} else {
		for _, fn := range st.GetFromClause() {
			var leftScope *Scope
			isLat := pgIsLateralNode(fn)
			if isLat && fromQ != nil {
				leftScope = sc.Child()
				leftScope.Attrs = fromQ.OutputAttrs()
			} else {
				leftScope = sc
			}
			nextQ := l.lowerFromNode(fn, leftScope)
			if nextQ == nil {
				return nil
			}
			if fromQ == nil {
				fromQ = nextQ
			} else {
				join := newJoin(l, fromQ, nextQ, ir.JoinCross, isLat)
				if join == nil {
					return nil
				}
				fromQ = join
			}
		}
	}
	sc.Attrs = fromQ.OutputAttrs()
	if scan, ok := fromQ.(*ir.Scan); ok {
		if _, cte := sc.CTEs[scan.Table]; !cte {
			if l.rowTables == nil {
				l.rowTables = make(map[*Scope]*schema.Table)
			}
			l.rowTables[sc], _ = sc.Schema.TableByName(scan.Table)
		}
	}
	for _, a := range sc.Attrs {
		if a.Type == schema.TypeTimestamp {
			l.profile.HasTimestampColumn = true
		}
	}

	cur := fromQ
	if st.GetWhereClause() != nil {
		pred := l.lowerExpr(st.GetWhereClause(), sc, false)
		if pred == nil {
			return nil
		}
		if ContainsAgg(pred) {
			l.addBlocking(CodeInvalidGroupBy, CategorySchema, "WHERE",
				"aggregate functions are not allowed in WHERE clause",
				"move aggregate predicates to a HAVING clause")
			return nil
		}
		cur = &ir.Filter{Input: cur, Pred: pred}
	}

	// Target list (SELECT projections).
	if len(st.GetTargetList()) == 0 {
		l.addBlocking(CodeSyntaxError, CategorySyntax, "SELECT", "empty SELECT projection list", "")
		return nil
	}
	var items []ir.ProjectItem
	hasAgg := false
	for idx, tn := range st.GetTargetList() {
		rt := tn.GetResTarget()
		if rt == nil {
			continue
		}
		// Check wildcard `*` or `t.*`.
		if cr := rt.GetVal().GetColumnRef(); cr != nil && pgHasStar(cr) {
			if len(cr.GetFields()) > 2 {
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "SELECT *", "schema-qualified wildcards are not modeled", "")
				return nil
			}
			tblFilter := pgStarTable(cr)
			expanded := wildcardItems(sc.Attrs, tblFilter)
			if len(expanded) == 0 {
				l.addBlocking(CodeUnknownTable, CategorySchema, "SELECT *",
					fmt.Sprintf("wildcard %s.* does not match any table in FROM", tblFilter), "")
				return nil
			}
			items = append(items, expanded...)
			continue
		}
		expr := l.lowerExpr(rt.GetVal(), sc, true)
		if expr == nil {
			return nil
		}
		if ContainsAgg(expr) {
			hasAgg = true
		}
		alias := strings.ToLower(rt.GetName())
		if alias == "" {
			if cr, ok := expr.(*ir.ColRef); ok {
				alias = cr.Name
			} else {
				alias = fmt.Sprintf("col_%d", idx+1)
			}
		}
		items = append(items, ir.ProjectItem{
			Expr:  expr,
			Alias: alias,
			Label: rt.GetName(),
			Type:  expr.ExprType(),
		})
	}

	// GROUP BY / HAVING / Aggregation / Projection + ORDER BY (supporting non-projected sort keys).
	hasGroupBy := len(st.GetGroupClause()) > 0
	hasHaving := st.GetHavingClause() != nil
	isAggQuery := hasGroupBy || hasAgg || hasHaving
	origProjCount := len(items)

	var groupExprs, allowed []ir.Expr
	var sets groupingSets
	var havingExpr ir.Expr
	if isAggQuery {
		l.profile.HasAggregates = true
		groupExprs, sets = l.lowerGroupingSets(st, sc, items)
		if sets == nil {
			return nil
		}

		allowed = append(slices.Clone(groupExprs), sc.groupDependencies(fromQ, sets.commonKeys(groupExprs), dialect.Postgres)...)
		for _, it := range items {
			if bad, ok := ValidateGroupByExpr(it.Expr, allowed); !ok {
				l.addBlocking(CodeInvalidGroupBy, CategorySchema, "GROUP BY",
					fmt.Sprintf("non-aggregated column %q in SELECT must appear in GROUP BY or be used in an aggregate function", bad),
					"add the column to GROUP BY or wrap it in an aggregate function")
				return nil
			}
		}

		if hasHaving {
			havingExpr = l.lowerExpr(st.GetHavingClause(), sc, true)
			if havingExpr == nil {
				return nil
			}
			if hasWindow(havingExpr) {
				l.addBlocking(CodeWindowFunction, CategorySchema, "HAVING", "window functions are not allowed in HAVING", "")
				return nil
			}
			if bad, ok := ValidateGroupByExpr(havingExpr, allowed); !ok {
				l.addBlocking(CodeInvalidGroupBy, CategorySchema, "HAVING",
					fmt.Sprintf("non-aggregated column %q in HAVING must appear in GROUP BY or be aggregated", bad), "")
				return nil
			}
			l.inspectCountThreshold(havingExpr)
		}
	}

	var distinctKeys []ir.Expr
	if len(distinct) > 0 && !isDistinct {
		distinctKeys = l.distinctKeys(distinct, sc, &items, isAggQuery, allowed)
		if distinctKeys == nil {
			return nil
		}
	}

	// Pre-resolve ORDER BY keys so non-projected FROM columns or aggregates can be
	// carried as hidden columns through Project/Aggregate -> Sort -> Limit, then stripped.
	var sortKeys []ir.OrderKey
	if len(st.GetSortClause()) > 0 {
		for idx, sn := range st.GetSortClause() {
			sb := sn.GetSortBy()
			if sb == nil {
				continue
			}
			if sb.GetSortbyDir() == pg_query.SortByDir_SORTBY_USING {
				l.addBlocking(CodeUnsupportedOperator, CategoryUnsupported, "ORDER BY USING",
					"ORDER BY ... USING <operator> is not supported", "")
				return nil
			}
			desc := sb.GetSortbyDir() == pg_query.SortByDir_SORTBY_DESC
			nullsFirst := dialect.Postgres.DefaultNullsFirst(desc)
			switch sb.GetSortbyNulls() {
			case pg_query.SortByNulls_SORTBY_NULLS_FIRST:
				nullsFirst = true
			case pg_query.SortByNulls_SORTBY_NULLS_LAST:
				nullsFirst = false
			}
			var keyRef *ir.ColRef
			if pos, ok := pgExtractIntConst(sb.GetNode()); ok {
				if pos < 1 || int(pos) > origProjCount {
					l.addBlocking(CodeSyntaxError, CategorySchema, "ORDER BY",
						fmt.Sprintf("ORDER BY positional index %d is out of range (1..%d)", pos, origProjCount), "")
					return nil
				}
				it := items[pos-1]
				keyRef = &ir.ColRef{Index: int(pos - 1), Name: it.Alias, Type: it.Type}
			} else {
				// First check bare output alias match in SELECT list.
				if cr := sb.GetNode().GetColumnRef(); cr != nil && !pgHasStar(cr) {
					parts := pgExtractStrings(cr.GetFields())
					if len(parts) == 1 {
						want := strings.ToLower(parts[0])
						for i := 0; i < origProjCount; i++ {
							if items[i].Alias == want {
								if keyRef != nil && !sameExpr(items[keyRef.Index].Expr, items[i].Expr) {
									l.addBlocking(CodeAmbiguousColumn, CategorySchema, "ORDER BY", fmt.Sprintf("ambiguous name %q", want), "")
									return nil
								}
								keyRef = &ir.ColRef{Index: i, Name: items[i].Alias, Type: items[i].Type}
							}
						}
					}
				}
				if keyRef == nil {
					if isDistinct {
						l.addBlocking(CodeInvalidGroupBy, CategorySchema, "ORDER BY",
							"for SELECT DISTINCT, ORDER BY expressions must appear in the select list", "")
						return nil
					}
					expr := l.lowerExpr(sb.GetNode(), sc, true)
					if expr == nil {
						return nil
					}
					if !isAggQuery && ContainsAgg(expr) {
						l.addBlocking(CodeInvalidGroupBy, CategoryUnsupported, "ORDER BY", "aggregation only in ORDER BY is not supported", "")
						return nil
					}
					if isAggQuery {
						if bad, ok := ValidateGroupByExpr(expr, allowed); !ok {
							l.addBlocking(CodeInvalidGroupBy, CategorySchema, "ORDER BY",
								fmt.Sprintf("non-aggregated column %q in ORDER BY must appear in GROUP BY", bad), "")
							return nil
						}
					}
					hiddenIdx := len(items)
					alias := fmt.Sprintf("__ord_%d", idx)
					items = append(items, ir.ProjectItem{Expr: expr, Alias: alias, Type: expr.ExprType()})
					keyRef = &ir.ColRef{Index: hiddenIdx, Name: alias, Type: expr.ExprType()}
				}
			}
			sortKeys = append(sortKeys, ir.OrderKey{
				Expr:       keyRef,
				Desc:       desc,
				NullsFirst: nullsFirst,
			})
		}
	}

	outAttrs := projectAttrs(items, sc.Attrs)
	if isAggQuery {
		agg := &ir.Aggregate{
			Input:    cur,
			GroupBy:  groupExprs,
			Having:   havingExpr,
			Items:    items,
			Distinct: isDistinct,
			Attrs:    outAttrs,
		}
		var err error
		cur, err = sc.groupedQuery(agg, sets)
		if err != nil {
			l.addBlocking(CodeGroupingSets, CategoryUnsupported, "GROUP BY", err.Error(), "")
			return nil
		}
	} else {
		cur = &ir.Project{
			Input:    cur,
			Items:    items,
			Distinct: isDistinct,
			Attrs:    outAttrs,
		}
	}

	if len(distinctKeys) > 0 {
		cur = l.distinctOn(cur, distinctKeys, sortKeys, items)
		if cur == nil {
			return nil
		}
	}
	if len(sortKeys) > 0 {
		cur = &ir.Sort{Input: cur, Keys: sortKeys}
	}

	if st.GetLimitCount() != nil || st.GetLimitOffset() != nil {
		cur = l.lowerLimit(st.GetLimitCount(), st.GetLimitOffset(), st.GetLimitOption(), cur)
		if cur == nil {
			return nil
		}
	}

	if len(cur.OutputAttrs()) > origProjCount {
		curAttrs := cur.OutputAttrs()
		stripItems := make([]ir.ProjectItem, origProjCount)
		stripAttrs := make([]ir.Attr, origProjCount)
		for i := 0; i < origProjCount; i++ {
			a := curAttrs[i]
			stripItems[i] = ir.ProjectItem{
				Expr:  &ir.ColRef{Index: i, Table: a.Table, Name: a.Name, Type: a.Type},
				Alias: a.Name,
				Type:  a.Type,
			}
			stripAttrs[i] = a
		}
		cur = &ir.Project{Input: cur, Items: stripItems, Attrs: stripAttrs}
	}

	if len(ctes) > 0 {
		return &ir.With{CTEs: ctes, Main: cur}
	}
	return cur
}

func (l *pgLowerer) lowerFromNode(n *pg_query.Node, sc *Scope) ir.Query {
	if rv := n.GetRangeVar(); rv != nil {
		if rv.GetSchemaname() != "" || rv.GetCatalogname() != "" {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "FROM", "schema-qualified tables are not modeled", "")
			return nil
		}
		tblName := strings.ToLower(rv.GetRelname())
		attrs, ok := sc.LookupTable(tblName)
		if !ok {
			l.addBlocking(CodeUnknownTable, CategorySchema, "FROM",
				fmt.Sprintf("unknown table %q (not found in schema or CTEs)", rv.GetRelname()),
				"provide CREATE TABLE DDL or JSON schema containing all referenced tables")
			return nil
		}
		if _, isCTE := sc.CTEs[tblName]; !isCTE {
			l.recordTable(tblName)
		}
		alias := tblName
		if rv.GetAlias() != nil && rv.GetAlias().GetAliasname() != "" {
			alias = strings.ToLower(rv.GetAlias().GetAliasname())
		}
		colAliases := pgExtractStrings(rv.GetAlias().GetColnames())
		if len(colAliases) > len(attrs) {
			l.addBlocking(CodeColumnCountMismatch, CategorySchema, "FROM", "too many table column aliases", "")
			return nil
		}
		for i := range attrs {
			attrs[i].Table = alias
			if i < len(colAliases) {
				attrs[i].Name = strings.ToLower(colAliases[i])
				attrs[i].Label = colAliases[i]
			}
		}
		return &ir.Scan{Table: tblName, Alias: alias, Attrs: attrs}
	}

	if je := n.GetJoinExpr(); je != nil {
		leftQ := l.lowerFromNode(je.GetLarg(), sc)
		if leftQ == nil {
			return nil
		}
		isLat := pgIsLateralNode(je.GetRarg())
		rightScope := sc
		if isLat {
			rightScope = sc.Child()
			rightScope.Attrs = leftQ.OutputAttrs()
		}
		rightQ := l.lowerFromNode(je.GetRarg(), rightScope)
		if rightQ == nil {
			return nil
		}
		var jt ir.JoinType
		switch je.GetJointype() {
		case pg_query.JoinType_JOIN_LEFT:
			jt = ir.JoinLeft
			l.profile.HasOuterJoin = true
		case pg_query.JoinType_JOIN_RIGHT:
			jt = ir.JoinRight
			l.profile.HasOuterJoin = true
		case pg_query.JoinType_JOIN_FULL:
			jt = ir.JoinFull
			l.profile.HasOuterJoin = true
		default:
			if je.GetQuals() == nil && len(je.GetUsingClause()) == 0 && !je.GetIsNatural() {
				jt = ir.JoinCross
			} else {
				jt = ir.JoinInner
			}
		}
		if isLat && (jt == ir.JoinRight || jt == ir.JoinFull) {
			l.addBlocking(CodeLateralJoin, CategoryUnsupported, "RIGHT/FULL LATERAL",
				"RIGHT/FULL JOIN LATERAL is invalid in PostgreSQL", "")
			return nil
		}

		join := newJoin(l, leftQ, rightQ, jt, isLat)
		if join == nil {
			return nil
		}
		var result ir.Query = join
		if je.GetIsNatural() || len(je.GetUsingClause()) > 0 {
			cols := pgExtractStrings(je.GetUsingClause())
			alias := strings.ToLower(je.GetJoinUsingAlias().GetAliasname())
			result = mergeJoinKeys(l, dialect.Postgres, join, cols, alias)
			if result == nil {
				return nil
			}
		} else if je.GetQuals() != nil {
			joinScope := sc.Child()
			joinScope.Attrs = join.Attrs
			join.On = l.lowerExpr(je.GetQuals(), joinScope, false)
			if join.On == nil {
				return nil
			}
		}
		if alias := je.GetAlias(); alias != nil {
			return renameRelation(l, result, strings.ToLower(alias.GetAliasname()), pgExtractStrings(alias.GetColnames()))
		}
		return result
	}

	if rs := n.GetRangeSubselect(); rs != nil {
		if rs.GetLateral() {
			l.profile.HasCorrelatedSubq = true
		}
		l.profile.HasSubqueries = true
		subSel := rs.GetSubquery().GetSelectStmt()
		if subSel == nil {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "FROM SUBQUERY", "unsupported subquery in FROM", "")
			return nil
		}
		alias := ""
		var colAliases []string
		if rs.GetAlias() != nil {
			alias = strings.ToLower(rs.GetAlias().GetAliasname())
			colAliases = pgExtractStrings(rs.GetAlias().GetColnames())
		}
		subQ := l.lowerSelect(subSel, sc)
		if subQ == nil {
			return nil
		}
		return renameRelation(l, subQ, alias, colAliases)
	}

	if rf := n.GetRangeFunction(); rf != nil {
		return l.lowerPGUnnest(rf, sc)
	}
	if n.GetRangeTableSample() != nil {
		l.addBlocking(CodeTableSampleUnsupported, CategoryUnsupported, "TABLESAMPLE",
			"TABLESAMPLE is non-deterministic and not supported", "")
		return nil
	}

	l.addBlocking(CodeUnsupportedOperator, CategoryUnsupported, "FROM",
		fmt.Sprintf("unsupported PostgreSQL FROM clause node %T", n.GetNode()), "")
	return nil
}

// VALUES and set operations have the same statement-level modifiers. Apply
// them inside the query block, before an enclosing FROM alias renames it.
func (l *pgLowerer) finishCompound(st *pg_query.SelectStmt, sc *Scope, ctes []ir.CTE, q ir.Query) ir.Query {
	if q == nil {
		return nil
	}
	if len(st.GetSortClause()) > 0 {
		out := sc.Child()
		out.Attrs = q.OutputAttrs()
		q = l.lowerSortClause(st.GetSortClause(), q, out, wildcardItems(out.Attrs, ""))
		if q == nil {
			return nil
		}
	}
	if st.GetLimitCount() != nil || st.GetLimitOffset() != nil {
		q = l.lowerLimit(st.GetLimitCount(), st.GetLimitOffset(), st.GetLimitOption(), q)
		if q == nil {
			return nil
		}
	}
	if len(ctes) != 0 {
		return &ir.With{CTEs: ctes, Main: q}
	}
	return q
}

func (l *pgLowerer) lowerValues(lists []*pg_query.Node, sc *Scope) ir.Query {
	var rows [][]ir.Expr
	var colCount int
	var colTypes []schema.DataType
	for _, rn := range lists {
		lst := rn.GetList()
		if lst == nil {
			continue
		}
		row := make([]ir.Expr, 0, len(lst.GetItems()))
		for i, item := range lst.GetItems() {
			ex := l.lowerExpr(item, sc, false)
			if ex == nil {
				return nil
			}
			row = append(row, ex)
			if len(colTypes) <= i {
				colTypes = append(colTypes, ex.ExprType())
			} else {
				tp, ok := commonColumnType(colTypes[i], ex.ExprType())
				if !ok {
					l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "VALUES",
						fmt.Sprintf("cannot model VALUES coercion in column %d", i+1), "cast to a common type")
					return nil
				}
				colTypes[i] = tp
			}
		}
		if colCount == 0 {
			colCount = len(row)
		} else if len(row) != colCount {
			l.addBlocking(CodeColumnCountMismatch, CategorySyntax, "VALUES",
				"VALUES rows must all have the same length", "")
			return nil
		}
		rows = append(rows, row)
	}
	attrs := make([]ir.Attr, colCount)
	for i := 0; i < colCount; i++ {
		name := fmt.Sprintf("column%d", i+1)
		tp := colTypes[i]
		if tp == schema.TypeUnknown {
			tp = schema.TypeInt
		}
		attrs[i] = ir.Attr{Name: name, Type: tp, Nullable: true}
	}
	return &ir.Values{Rows: rows, Attrs: attrs}
}

func (l *pgLowerer) lowerSortClause(sortNodes []*pg_query.Node, input ir.Query, outScope *Scope, projItems []ir.ProjectItem) ir.Query {
	var keys []ir.OrderKey
	for _, sn := range sortNodes {
		sb := sn.GetSortBy()
		if sb == nil {
			continue
		}
		if sb.GetSortbyDir() == pg_query.SortByDir_SORTBY_USING {
			l.addBlocking(CodeUnsupportedOperator, CategoryUnsupported, "ORDER BY USING",
				"ORDER BY ... USING <operator> is not supported", "")
			return nil
		}
		desc := sb.GetSortbyDir() == pg_query.SortByDir_SORTBY_DESC
		nullsFirst := dialect.Postgres.DefaultNullsFirst(desc)
		switch sb.GetSortbyNulls() {
		case pg_query.SortByNulls_SORTBY_NULLS_FIRST:
			nullsFirst = true
		case pg_query.SortByNulls_SORTBY_NULLS_LAST:
			nullsFirst = false
		}
		ke := l.lowerGroupOrOrderExpr(sb.GetNode(), outScope, projItems, true)
		if ke == nil {
			return nil
		}
		keys = append(keys, ir.OrderKey{
			Expr:       ke,
			Desc:       desc,
			NullsFirst: nullsFirst,
		})
	}
	return &ir.Sort{Input: input, Keys: keys}
}

func (l *pgLowerer) lowerLimit(countNode, offsetNode *pg_query.Node, opt pg_query.LimitOption, input ir.Query) ir.Query {
	if opt == pg_query.LimitOption_LIMIT_OPTION_WITH_TIES {
		l.addBlocking(CodeWithTiesUnsupported, CategoryUnsupported, "FETCH WITH TIES",
			"FETCH FIRST ... WITH TIES is not supported",
			"use standard LIMIT / FETCH FIRST ... ROWS ONLY or verify against Postgres")
		return nil
	}
	var countPtr *int64
	var countExpr ir.Expr
	var offset int64
	var offsetExpr ir.Expr
	// LIMIT ALL is parsed as a NULL constant, and OFFSET NULL means zero.
	if countNode.GetAConst().GetIsnull() {
		countNode = nil
	}
	if offsetNode.GetAConst().GetIsnull() {
		offsetNode = nil
	}
	if countNode == nil && offsetNode == nil {
		return input
	}
	if countNode != nil {
		if v, ok := pgExtractIntConst(countNode); ok {
			if v < 0 {
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "LIMIT",
					"LIMIT/FETCH count must be non-negative", "")
				return nil
			}
			countPtr = &v
		} else if p := l.extractPGParam(countNode); p != nil {
			p.Type = schema.TypeInt
			countExpr = p
			l.profile.HasSymbolicLimit = true
		} else {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "LIMIT",
				"LIMIT/FETCH count must be a non-negative integer constant or query parameter", "")
			return nil
		}
	}
	if offsetNode != nil {
		if v, ok := pgExtractIntConst(offsetNode); ok {
			if v < 0 {
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "OFFSET",
					"OFFSET must be non-negative", "")
				return nil
			}
			offset = v
		} else if p := l.extractPGParam(offsetNode); p != nil {
			p.Type = schema.TypeInt
			offsetExpr = p
			l.profile.HasSymbolicLimit = true
		} else {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "OFFSET",
				"OFFSET must be a non-negative integer constant or query parameter", "")
			return nil
		}
	}
	total := offset
	if countPtr != nil {
		total = addThreshold(total, *countPtr)
	}
	if total > l.profile.MaxLimitOffset {
		l.profile.MaxLimitOffset = total
	}
	return &ir.Limit{
		Input:      input,
		Count:      countPtr,
		CountExpr:  countExpr,
		Offset:     offset,
		OffsetExpr: offsetExpr,
	}
}

func (l *pgLowerer) extractPGParam(n *pg_query.Node) *ir.ParamRef {
	if n == nil {
		return nil
	}
	if pr := n.GetParamRef(); pr != nil {
		return l.makePGParamRef(int(pr.GetNumber()))
	}
	if tc := n.GetTypeCast(); tc != nil {
		if l.unsupportedTypeName(tc.GetTypeName()) {
			return nil
		}
		p := l.extractPGParam(tc.GetArg())
		if p != nil && tc.GetTypeName() != nil {
			rawType := pgExtractTypeName(tc.GetTypeName())
			p.Type = schema.NormalizeSQLType(rawType)
			p.BitWidth, p.Precision, p.Scale = schema.ParseNumericSpec(rawType)
			if len(tc.GetTypeName().GetArrayBounds()) > 0 {
				p.IsArray = true
			}
		}
		return p
	}
	return nil
}

func (l *pgLowerer) makePGParamRef(num int) (ref *ir.ParamRef) {
	defer func() { l.params = append(l.params, ref) }()
	l.profile.HasSymbolicParams = true
	if m, ok := l.paramMeta[num]; ok {
		return &ir.ParamRef{
			Name:     m.Name,
			Index:    num,
			Type:     schema.TypeUnknown,
			Nullable: m.Nullable,
			IsArray:  m.IsArray,
		}
	}
	return &ir.ParamRef{
		Name:     fmt.Sprintf("$%d", num),
		Index:    num,
		Type:     schema.TypeUnknown,
		Nullable: true,
	}
}

func (l *pgLowerer) lowerGroupOrOrderExpr(n *pg_query.Node, sc *Scope, projItems []ir.ProjectItem, isOrderBy bool) ir.Expr {
	if pos, ok := pgExtractIntConst(n); ok {
		if pos >= 1 && int(pos) <= len(projItems) {
			if isOrderBy {
				a := sc.Attrs[pos-1]
				return &ir.ColRef{Index: int(pos - 1), Table: a.Table, Name: a.Name, Type: a.Type}
			}
			return projItems[pos-1].Expr
		}
		l.addBlocking(CodeSyntaxError, CategorySchema, "ORDINAL",
			fmt.Sprintf("positional index %d is out of range (1..%d)", pos, len(projItems)), "")
		return nil
	}
	if !isOrderBy {
		if cr := n.GetColumnRef(); cr != nil && !pgHasStar(cr) {
			parts := pgExtractStrings(cr.GetFields())
			if len(parts) == 1 {
				res := sc.ResolveColumn("", parts[0])
				if res.NotFound {
					want := strings.ToLower(parts[0])
					for _, it := range projItems {
						if it.Alias == want {
							return it.Expr
						}
					}
				}
			}
		}
	}
	return l.lowerExpr(n, sc, isOrderBy)
}

func (l *pgLowerer) lowerExpr(n *pg_query.Node, sc *Scope, allowAgg bool) ir.Expr {
	if n == nil {
		return nil
	}

	if cr := n.GetColumnRef(); cr != nil {
		parts := pgExtractStrings(cr.GetFields())
		if len(parts) == 0 || pgHasStar(cr) {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "COLUMN_REF", "unexpected wildcard in expression", "")
			return nil
		}
		if len(parts) > 2 {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "COLUMN", "schema-qualified columns are not modeled", "")
			return nil
		}
		var tbl, col string
		if len(parts) == 1 {
			col = parts[0]
		} else {
			tbl = parts[len(parts)-2]
			col = parts[len(parts)-1]
		}
		res := sc.ResolveColumn(tbl, col)
		if res.Ambiguous {
			l.addBlocking(CodeAmbiguousColumn, CategorySchema, "COLUMN",
				fmt.Sprintf("ambiguous column reference %q", FormatColName(tbl, col)),
				"qualify the column with its table name or alias")
			return nil
		}
		if res.NotFound {
			l.addBlocking(CodeUnknownColumn, CategorySchema, "COLUMN",
				fmt.Sprintf("unknown column %q", FormatColName(tbl, col)),
				"verify column name against table schema and FROM aliases")
			return nil
		}
		if res.Correlated {
			l.profile.HasCorrelatedSubq = true
		}
		return res.Col
	}

	if ac := n.GetAConst(); ac != nil {
		if ac.GetIsnull() {
			return &ir.Literal{IsNull: true, Type: schema.TypeUnknown}
		}
		if iv := ac.GetIval(); iv != nil {
			return &ir.Literal{Type: schema.TypeInt, IntVal: int64(iv.GetIval())}
		}
		if fv := ac.GetFval(); fv != nil {
			// PostgreSQL's parser also stores integers outside int4 as Fval.
			text := fv.GetFval()
			if i, err := strconv.ParseInt(text, 10, 64); err == nil {
				return &ir.Literal{Type: schema.TypeInt, IntVal: i}
			}
			l.profile.HasFloatOrAvg = true
			return &ir.Literal{Type: schema.TypeFloat, Exact: text}
		}
		if bv := ac.GetBoolval(); bv != nil {
			return &ir.Literal{Type: schema.TypeBool, BoolVal: bv.GetBoolval()}
		}
		if sv := ac.GetSval(); sv != nil {
			s := sv.GetSval()
			if isISOTimestamp(s) || isISODate(s) {
				tp := schema.TypeTimestamp
				if isISODate(s) {
					tp = schema.TypeDate
				}
				if validImplicitTime(s, tp) {
					return &ir.Literal{Type: tp, StrVal: s}
				}
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, string(tp),
					"invalid or ambiguous temporal literal; use explicit TIMESTAMP or TIMESTAMPTZ for nonzero offsets", "")
				return nil
			}
			return &ir.Literal{Type: schema.TypeString, StrVal: s}
		}
		l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "CONST", "unsupported PostgreSQL constant literal", "")
		return nil
	}

	if pr := n.GetParamRef(); pr != nil {
		return l.makePGParamRef(int(pr.GetNumber()))
	}

	if be := n.GetBoolExpr(); be != nil {
		switch be.GetBoolop() {
		case pg_query.BoolExprType_NOT_EXPR:
			arg := l.lowerExpr(be.GetArgs()[0], sc, allowAgg)
			if arg == nil {
				return nil
			}
			return &ir.UnaryExpr{Op: ir.UnaryNot, Arg: arg, Type: schema.TypeBool}
		case pg_query.BoolExprType_AND_EXPR, pg_query.BoolExprType_OR_EXPR:
			op := ir.BinAnd
			if be.GetBoolop() == pg_query.BoolExprType_OR_EXPR {
				op = ir.BinOr
			}
			var cur ir.Expr
			for _, a := range be.GetArgs() {
				ex := l.lowerExpr(a, sc, allowAgg)
				if ex == nil {
					return nil
				}
				if cur == nil {
					cur = ex
				} else {
					cur = &ir.BinaryExpr{Op: op, Left: cur, Right: ex, Type: schema.TypeBool}
				}
			}
			return cur
		}
	}

	if nt := n.GetNullTest(); nt != nil {
		op := ir.UnaryIsNull
		if nt.GetNulltesttype() == pg_query.NullTestType_IS_NOT_NULL {
			op = ir.UnaryIsNotNull
		}
		// A row containing both NULL and non-NULL fields satisfies neither
		// IS NULL nor IS NOT NULL.
		args := l.operands(nt.GetArg(), sc, allowAgg)
		if args == nil {
			return nil
		}
		for i, arg := range args {
			args[i] = &ir.UnaryExpr{Op: op, Arg: arg, Type: schema.TypeBool}
		}
		return conjoin(args)
	}

	if bt := n.GetBooleanTest(); bt != nil {
		arg := l.lowerExpr(bt.GetArg(), sc, allowAgg)
		if arg == nil {
			return nil
		}
		var op ir.UnaryOp
		switch bt.GetBooltesttype() {
		case pg_query.BoolTestType_IS_TRUE:
			op = ir.UnaryIsTrue
		case pg_query.BoolTestType_IS_NOT_TRUE:
			op = ir.UnaryIsNotTrue
		case pg_query.BoolTestType_IS_FALSE:
			op = ir.UnaryIsFalse
		case pg_query.BoolTestType_IS_NOT_FALSE:
			op = ir.UnaryIsNotFalse
		case pg_query.BoolTestType_IS_UNKNOWN:
			op = ir.UnaryIsNull
		case pg_query.BoolTestType_IS_NOT_UNKNOWN:
			op = ir.UnaryIsNotNull
		}
		return &ir.UnaryExpr{Op: op, Arg: arg, Type: schema.TypeBool}
	}

	if ae := n.GetAExpr(); ae != nil {
		return l.lowerPGAExpr(ae, sc, allowAgg)
	}

	if ce := n.GetCaseExpr(); ce != nil {
		var baseVal ir.Expr
		if ce.GetArg() != nil {
			baseVal = l.lowerExpr(ce.GetArg(), sc, allowAgg)
			if baseVal == nil {
				return nil
			}
		}
		var whens []ir.CaseWhen
		resType := schema.TypeUnknown
		for _, an := range ce.GetArgs() {
			cw := an.GetCaseWhen()
			if cw == nil {
				continue
			}
			cond := l.lowerExpr(cw.GetExpr(), sc, allowAgg)
			res := l.lowerExpr(cw.GetResult(), sc, allowAgg)
			if cond == nil || res == nil {
				return nil
			}
			if baseVal != nil {
				cond = &ir.BinaryExpr{Op: ir.BinEq, Left: baseVal, Right: cond, Type: schema.TypeBool}
			}
			resType = commonResultType(resType, res.ExprType())
			whens = append(whens, ir.CaseWhen{Cond: cond, Result: res})
		}
		var elseExpr ir.Expr
		if ce.GetDefresult() != nil {
			elseExpr = l.lowerExpr(ce.GetDefresult(), sc, allowAgg)
			if elseExpr == nil {
				return nil
			}
			resType = commonResultType(resType, elseExpr.ExprType())
		}
		if resType == schema.TypeUnknown {
			resType = schema.TypeInt
		}
		return &ir.CaseExpr{Whens: whens, Else: elseExpr, Type: resType}
	}

	if co := n.GetCoalesceExpr(); co != nil {
		var args []ir.Expr
		tp := schema.TypeUnknown
		for _, a := range co.GetArgs() {
			ex := l.lowerExpr(a, sc, allowAgg)
			if ex == nil {
				return nil
			}
			tp = commonResultType(tp, ex.ExprType())
			args = append(args, ex)
		}
		if tp == schema.TypeUnknown {
			tp = schema.TypeInt
		}
		return &ir.CoalesceExpr{Args: args, Type: tp}
	}

	if mm := n.GetMinMaxExpr(); mm != nil {
		var args []ir.Expr
		tp := schema.TypeUnknown
		for _, a := range mm.GetArgs() {
			ex := l.lowerExpr(a, sc, allowAgg)
			if ex == nil {
				return nil
			}
			if tp == schema.TypeUnknown && ex.ExprType() != schema.TypeUnknown {
				tp = ex.ExprType()
			}
			args = append(args, ex)
		}
		if tp == schema.TypeUnknown {
			tp = schema.TypeFloat
		}
		ufName := "greatest"
		if mm.GetOp() == pg_query.MinMaxOp_IS_LEAST {
			ufName = "least"
		}
		if exact := extremaType(args); exact != schema.TypeUnknown {
			tp = exact
		} else {
			recordUF(&l.profile, ufName)
		}
		return &ir.FuncExpr{
			Name:       ufName,
			Args:       args,
			Type:       tp,
			StrictNull: false, // PostgreSQL GREATEST/LEAST ignore NULLs
		}
	}

	if cc := n.GetCollateClause(); cc != nil {
		if len(cc.GetCollname()) > 1 {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "COLLATE", "schema-qualified collations are not modeled", "")
			return nil
		}
		arg := l.lowerExpr(cc.GetArg(), sc, allowAgg)
		if arg == nil {
			return nil
		}
		collName := strings.Join(pgExtractStrings(cc.GetCollname()), ".")
		return &ir.FuncExpr{Name: "collate:" + collName, Args: []ir.Expr{arg}, Type: arg.ExprType(), StrictNull: true}
	}

	if tc := n.GetTypeCast(); tc != nil {
		if l.unsupportedTypeName(tc.GetTypeName()) {
			return nil
		}
		rawType := pgExtractTypeName(tc.GetTypeName())
		targetType := schema.NormalizeSQLType(rawType)
		if strings.EqualFold(rawType, "interval") {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "INTERVAL",
				"only literal intervals added to or subtracted from temporal values are supported", "")
			return nil
		}
		if temporalType(targetType) && len(tc.GetTypeName().GetArrayBounds()) == 0 {
			if len(tc.GetTypeName().GetTypmods()) > 0 {
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, rawType, "timestamp precision casts are not supported", "")
				return nil
			}
			if val := tc.GetArg().GetAConst().GetSval(); val != nil {
				if lit := parseTemporalLiteral(val.GetSval(), targetType, strings.EqualFold(rawType, "timestamptz")); lit != nil {
					return lit
				}
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, rawType, "invalid or unsupported temporal literal", "")
				return nil
			}
		}
		bw, prec, scale := schema.ParseNumericSpec(rawType)
		if mods := tc.GetTypeName().GetTypmods(); len(mods) > 0 && targetType == schema.TypeFloat {
			upper := strings.ToUpper(rawType)
			if upper == "NUMERIC" || upper == "DECIMAL" {
				if ac := mods[0].GetAConst(); ac != nil && ac.GetIval() != nil {
					prec = int(ac.GetIval().GetIval())
				}
				if len(mods) >= 2 {
					if ac := mods[1].GetAConst(); ac != nil && ac.GetIval() != nil {
						scale = int(ac.GetIval().GetIval())
					}
				}
			}
		}
		// Array-typed parameter cast, e.g. `$1::uuid[]` or `sqlc.arg(ids)::bigint[]`.
		if len(tc.GetTypeName().GetArrayBounds()) > 0 {
			if p := l.extractPGParam(tc.GetArg()); p != nil {
				p.IsArray = true
				p.Type = targetType
				p.BitWidth, p.Precision, p.Scale = bw, prec, scale
				return p
			}
		}
		arg := l.lowerExpr(tc.GetArg(), sc, allowAgg)
		if arg == nil {
			return nil
		}
		if strings.EqualFold(rawType, "jsonb") && len(tc.GetTypeName().GetArrayBounds()) == 0 {
			if doc := jsonLiteral(arg); doc != nil {
				return doc
			}
			recordUF(&l.profile, "jsonb_cast")
			return jsonCall("jsonb_cast", arg)
		}
		if lit, ok := arg.(*ir.Literal); ok && lit.Type == schema.TypeString && !lit.IsNull &&
			(targetType == schema.TypeFloat || targetType == schema.TypeInt) {
			text := strings.TrimSpace(lit.StrVal)
			if text == "" {
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "CAST", "empty numeric literal", "")
				return nil
			}
			arg = &ir.Literal{Type: schema.TypeFloat, Exact: text}
		}
		if temporalType(targetType) && !temporalType(arg.ExprType()) && arg.ExprType() != schema.TypeUnknown {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, rawType, "unsupported conversion to a temporal type", "")
			return nil
		}
		if targetType == schema.TypeFloat {
			l.profile.HasFloatOrAvg = true
		}
		return &ir.CastExpr{Arg: arg, TargetType: targetType, BitWidth: bw, Precision: prec, Scale: scale}
	}

	if g := n.GetGroupingFunc(); g != nil {
		if !allowAgg || l.inAgg || len(g.GetArgs()) == 0 || len(g.GetArgs()) > 31 {
			l.addBlocking(CodeInvalidGroupBy, CategorySchema, "GROUPING", "GROUPING requires 1 to 31 grouping expressions in a grouped query", "")
			return nil
		}
		return sc.grouping(len(g.GetArgs()), func(i int) ir.Expr { return l.lowerExpr(g.GetArgs()[i], sc, false) })
	}
	if fc := n.GetFuncCall(); fc != nil {
		return l.lowerPGFuncCall(fc, sc, allowAgg)
	}
	if ja := n.GetJsonArrayAgg(); ja != nil {
		c := ja.GetConstructor()
		if c.GetOutput() != nil || c.GetOver() != nil || ja.GetAbsentOnNull() ||
			ja.GetArg().GetFormat().GetFormatType() == pg_query.JsonFormatType_JS_FORMAT_JSON {
			l.addBlocking(CodeUnsupportedAggregate, CategoryUnsupported, "JSON_ARRAYAGG",
				"only ordered JSON_ARRAYAGG with NULL ON NULL and default JSON format is supported", "")
			return nil
		}
		return l.lowerPGCollection("JSON_AGG", &pg_query.FuncCall{
			Args: []*pg_query.Node{ja.GetArg().GetRawExpr()}, AggFilter: c.GetAggFilter(), AggOrder: c.GetAggOrder(),
		}, sc, allowAgg)
	}

	if sl := n.GetSubLink(); sl != nil {
		return l.lowerPGSubLink(sl, sc, allowAgg)
	}

	if svf := n.GetSqlvalueFunction(); svf != nil {
		if l.symbolicNow {
			switch svf.GetOp() {
			case pg_query.SQLValueFunctionOp_SVFOP_CURRENT_DATE:
				return symbolicClock(dialect.Postgres, true)
			case pg_query.SQLValueFunctionOp_SVFOP_CURRENT_TIMESTAMP:
				return symbolicClock(dialect.Postgres, false)
			}
		}
		l.addBlocking(CodeNonDeterministicFunc, CategoryUnsupported, svf.GetOp().String(),
			fmt.Sprintf("time/session-dependent SQL value function %s cannot be formally verified as equivalent", svf.GetOp().String()),
			"replace CURRENT_TIMESTAMP / CURRENT_DATE / CURRENT_USER with explicit parameters or verify via runtime testing")
		return nil
	}

	if n.GetArrayExpr() != nil || n.GetAIndirection() != nil {
		l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "ARRAY/JSON",
			"PostgreSQL array/indirection expressions are not supported by VeriEQL",
			"verify array/JSON queries via Postgres execution testing")
		return nil
	}

	l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, fmt.Sprintf("%T", n.GetNode()),
		fmt.Sprintf("unsupported PostgreSQL expression node %T", n.GetNode()), "")
	return nil
}

func (l *pgLowerer) lowerPGAExpr(ae *pg_query.A_Expr, sc *Scope, allowAgg bool) ir.Expr {
	if len(ae.GetName()) > 1 {
		l.addBlocking(CodeUnsupportedOperator, CategoryUnsupported, "OPERATOR", "schema-qualified operators are not modeled", "")
		return nil
	}
	opName := strings.Join(pgExtractStrings(ae.GetName()), "")

	switch ae.GetKind() {
	case pg_query.A_Expr_Kind_AEXPR_LIKE, pg_query.A_Expr_Kind_AEXPR_ILIKE, pg_query.A_Expr_Kind_AEXPR_SIMILAR:
		left := l.lowerExpr(ae.GetLexpr(), sc, allowAgg)
		right := l.lowerExpr(ae.GetRexpr(), sc, allowAgg)
		if left == nil || right == nil {
			return nil
		}
		ufName := "like"
		if ae.GetKind() == pg_query.A_Expr_Kind_AEXPR_ILIKE {
			ufName = "ilike"
		} else if ae.GetKind() == pg_query.A_Expr_Kind_AEXPR_SIMILAR {
			ufName = "similar_to"
		}
		recordUF(&l.profile, ufName)
		res := ir.Expr(&ir.FuncExpr{
			Name:       ufName,
			Args:       []ir.Expr{left, right},
			Type:       schema.TypeBool,
			StrictNull: true,
		})
		if strings.HasPrefix(opName, "!") {
			return &ir.UnaryExpr{Op: ir.UnaryNot, Arg: res, Type: schema.TypeBool}
		}
		return res

	case pg_query.A_Expr_Kind_AEXPR_OP_ANY, pg_query.A_Expr_Kind_AEXPR_OP_ALL:
		lhs := l.lowerExpr(ae.GetLexpr(), sc, allowAgg)
		if lhs == nil {
			return nil
		}
		isAll := ae.GetKind() == pg_query.A_Expr_Kind_AEXPR_OP_ALL
		binOp := pgComparison(opName)
		if binOp == "" {
			l.addBlocking(CodeQuantifiedSubquery, CategoryUnsupported, opName+" ANY/ALL",
				fmt.Sprintf("quantified array operator %q is not supported", opName), "")
			return nil
		}
		// Literal ARRAY[a, b, c], including explicitly typed empty arrays.
		rhs := ae.GetRexpr()
		elementType := schema.TypeUnknown
		var elementWidth int
		if cast := rhs.GetTypeCast(); cast != nil && (cast.GetArg().GetAArrayExpr() != nil || cast.GetArg().GetAConst().GetIsnull()) {
			tn := cast.GetTypeName()
			if l.unsupportedTypeName(tn) {
				return nil
			}
			raw := pgExtractTypeName(tn)
			elementType = schema.NormalizeSQLType(raw)
			elementWidth, _, _ = schema.ParseNumericSpec(raw)
			if len(tn.GetArrayBounds()) != 1 || len(tn.GetTypmods()) != 0 || elementType == schema.TypeUnknown {
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "ANY/ALL", "unsupported array cast", "")
				return nil
			}
			rhs = cast.GetArg()
		}
		if rhs.GetAConst().GetIsnull() {
			return boolBinary(ir.BinEq, lhs, &ir.Literal{IsNull: true, Type: lhs.ExprType()})
		}
		if arr := rhs.GetAArrayExpr(); arr != nil {
			var elems []ir.Expr
			for _, el := range arr.GetElements() {
				ex := l.lowerExpr(el, sc, allowAgg)
				if ex == nil {
					return nil
				}
				if elementType != schema.TypeUnknown && ex.ExprType() != schema.TypeUnknown && elementType != ex.ExprType() {
					l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "ANY/ALL", "implicit array element conversion is not modeled", "")
					return nil
				}
				if elementType != schema.TypeUnknown {
					ex = &ir.CastExpr{Arg: ex, TargetType: elementType, BitWidth: elementWidth}
				}
				elems = append(elems, ex)
			}
			if len(elems) == 0 {
				if elementType == schema.TypeUnknown {
					l.addBlocking(CodeUnsupportedExpr, CategorySchema, "ANY/ALL", "empty array requires a type", "cast ARRAY[] to the desired array type")
					return nil
				}
				return &ir.InListExpr{Expr: lhs, Not: isAll}
			}
			if !isAll && binOp == ir.BinEq {
				return &ir.InListExpr{Expr: lhs, List: elems, Not: false}
			}
			if isAll && binOp == ir.BinNeq {
				return &ir.InListExpr{Expr: lhs, List: elems, Not: true}
			}
			// General op ANY/ALL over literal ARRAY[...]: expand directly.
			combOp := ir.BinOr
			if isAll {
				combOp = ir.BinAnd
			}
			var cur ir.Expr
			for _, el := range elems {
				cmp := &ir.BinaryExpr{Op: binOp, Left: lhs, Right: el, Type: schema.TypeBool}
				if cur == nil {
					cur = cmp
				} else {
					cur = &ir.BinaryExpr{Op: combOp, Left: cur, Right: cmp, Type: schema.TypeBool}
				}
			}
			return cur
		}
		// Symbolic array parameter: `$1` or `$1::uuid[]` or `sqlc.arg(ids)::bigint[]`.
		if p := l.extractPGParam(ae.GetRexpr()); p != nil {
			elemType := p.Type
			if elemType == schema.TypeUnknown {
				elemType = lhs.ExprType()
			}
			if elemType == schema.TypeString {
				l.profile.HasStringEquality = true
			}
			return &ir.ArrayAnyExpr{
				Elem:       lhs,
				ArrayParam: p.Name,
				ElemType:   elemType,
				BitWidth:   p.BitWidth,
				Op:         binOp,
				All:        isAll,
				Nullable:   p.Nullable,
			}
		}
		l.addBlocking(CodeQuantifiedSubquery, CategoryUnsupported, "ANY/ALL",
			"quantified array comparisons (= ANY / ALL) only support literal ARRAY[...] or symbolic array parameters ($1::T[])",
			"pass an array parameter ($1::T[]) or rewrite using IN (...)")
		return nil

	case pg_query.A_Expr_Kind_AEXPR_NULLIF:
		left := l.lowerExpr(ae.GetLexpr(), sc, allowAgg)
		right := l.lowerExpr(ae.GetRexpr(), sc, allowAgg)
		if left == nil || right == nil {
			return nil
		}
		return &ir.NullIfExpr{Left: left, Right: right, Type: left.ExprType()}

	case pg_query.A_Expr_Kind_AEXPR_DISTINCT, pg_query.A_Expr_Kind_AEXPR_NOT_DISTINCT:
		op := ir.BinIsDistinctFrom
		if ae.GetKind() == pg_query.A_Expr_Kind_AEXPR_NOT_DISTINCT {
			op = ir.BinNullSafeEq
		}
		return compareRows(l, op, l.operands(ae.GetLexpr(), sc, allowAgg), l.operands(ae.GetRexpr(), sc, allowAgg))

	case pg_query.A_Expr_Kind_AEXPR_IN:
		lst := ae.GetRexpr().GetList()
		if lst == nil {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "IN", "unsupported IN list expression", "")
			return nil
		}
		if ae.GetLexpr().GetRowExpr() != nil {
			args := l.operands(ae.GetLexpr(), sc, allowAgg)
			return rowInList(l, args, lst.GetItems(), opName == "<>", sc, allowAgg, l.operands)
		}
		lhs := l.lowerExpr(ae.GetLexpr(), sc, allowAgg)
		if lhs == nil {
			return nil
		}
		var items []ir.Expr
		for _, it := range lst.GetItems() {
			ex := l.lowerExpr(it, sc, allowAgg)
			if ex == nil {
				return nil
			}
			items = append(items, ex)
		}
		// sqlc.slice(...) inside IN (...) -> symbolic array membership!
		if len(items) == 1 {
			if p, ok := items[0].(*ir.ParamRef); ok && p.IsArray {
				elemType := p.Type
				if elemType == schema.TypeUnknown {
					elemType = lhs.ExprType()
				}
				if opName == "<>" {
					return &ir.ArrayAnyExpr{
						Elem:       lhs,
						ArrayParam: p.Name,
						ElemType:   elemType,
						Op:         ir.BinNeq,
						All:        true,
						Nullable:   p.Nullable,
					}
				}
				return &ir.ArrayAnyExpr{
					Elem:       lhs,
					ArrayParam: p.Name,
					ElemType:   elemType,
					Op:         ir.BinEq,
					All:        false,
					Nullable:   p.Nullable,
				}
			}
		}
		return &ir.InListExpr{Expr: lhs, List: items, Not: opName == "<>"}

	case pg_query.A_Expr_Kind_AEXPR_BETWEEN, pg_query.A_Expr_Kind_AEXPR_NOT_BETWEEN,
		pg_query.A_Expr_Kind_AEXPR_BETWEEN_SYM, pg_query.A_Expr_Kind_AEXPR_NOT_BETWEEN_SYM:
		val := l.operands(ae.GetLexpr(), sc, allowAgg)
		lst := ae.GetRexpr().GetList()
		if val == nil || lst == nil || len(lst.GetItems()) != 2 {
			return nil
		}
		lo := l.operands(lst.GetItems()[0], sc, allowAgg)
		hi := l.operands(lst.GetItems()[1], sc, allowAgg)
		if lo == nil || hi == nil {
			return nil
		}
		inRange := func(a, b []ir.Expr) ir.Expr {
			return boolBinary(ir.BinAnd, compareRows(l, ir.BinGte, val, a), compareRows(l, ir.BinLte, val, b))
		}
		pred := inRange(lo, hi)
		if l.hasBlocking() {
			return nil
		}
		if ae.GetKind() == pg_query.A_Expr_Kind_AEXPR_BETWEEN_SYM || ae.GetKind() == pg_query.A_Expr_Kind_AEXPR_NOT_BETWEEN_SYM {
			pred = &ir.BinaryExpr{Op: ir.BinOr, Left: pred, Right: inRange(hi, lo), Type: schema.TypeBool}
		}
		if ae.GetKind() == pg_query.A_Expr_Kind_AEXPR_NOT_BETWEEN || ae.GetKind() == pg_query.A_Expr_Kind_AEXPR_NOT_BETWEEN_SYM {
			return &ir.UnaryExpr{Op: ir.UnaryNot, Arg: pred, Type: schema.TypeBool}
		}
		return pred

	case pg_query.A_Expr_Kind_AEXPR_OP:
		if ae.GetLexpr() != nil && (opName == "+" || opName == "-") && pgInterval(ae.GetRexpr()) {
			return l.lowerInterval(ae.GetLexpr(), ae.GetRexpr(), opName == "-", sc, allowAgg)
		}
		if opName == "+" && pgInterval(ae.GetLexpr()) {
			return l.lowerInterval(ae.GetRexpr(), ae.GetLexpr(), false, sc, allowAgg)
		}
		// Unary prefix operator (Lexpr == nil).
		if ae.GetLexpr() == nil {
			arg := l.lowerExpr(ae.GetRexpr(), sc, allowAgg)
			if arg == nil {
				return nil
			}
			switch opName {
			case "+":
				return arg
			case "-":
				return &ir.UnaryExpr{Op: ir.UnaryNeg, Arg: arg, Type: arg.ExprType()}
			default:
				l.addBlocking(CodeUnsupportedOperator, CategoryUnsupported, opName,
					fmt.Sprintf("unsupported PostgreSQL unary operator %q", opName), "")
				return nil
			}
		}

		if op := pgComparison(opName); op != "" {
			left := l.operands(ae.GetLexpr(), sc, allowAgg)
			if sl := ae.GetRexpr().GetSubLink(); len(left) > 1 && sl.GetSubLinkType() == pg_query.SubLinkType_EXPR_SUBLINK && sl.GetSubselect().GetSelectStmt() != nil {
				l.profile.HasSubqueries = true
				return compareSubquery(l, &ir.InSubqueryExpr{
					Exprs: left, Subquery: l.lowerSelect(sl.GetSubselect().GetSelectStmt(), sc), Op: op, Single: true,
				})
			}
			right := l.operands(ae.GetRexpr(), sc, allowAgg)
			if len(left) == 1 && len(right) == 1 && (op == ir.BinEq || op == ir.BinNeq) {
				if l.isJSONB(left[0], sc) {
					if doc := jsonLiteral(right[0]); doc != nil {
						right[0] = doc
					}
				} else if l.isJSONB(right[0], sc) {
					if doc := jsonLiteral(left[0]); doc != nil {
						left[0] = doc
					}
				}
			}
			return compareRows(l, op, left, right)
		}

		// Regex, string concat, and JSON/JSONB operators -> sound Uninterpreted Functions.
		switch opName {
		case "~", "~*", "!~", "!~*":
			left := l.lowerExpr(ae.GetLexpr(), sc, allowAgg)
			right := l.lowerExpr(ae.GetRexpr(), sc, allowAgg)
			if left == nil || right == nil {
				return nil
			}
			ufName := "pg_regex"
			if opName == "~*" || opName == "!~*" {
				ufName = "pg_regex_ci"
			}
			recordUF(&l.profile, ufName)
			res := ir.Expr(&ir.FuncExpr{
				Name:       ufName,
				Args:       []ir.Expr{left, right},
				Type:       schema.TypeBool,
				StrictNull: true,
			})
			if strings.HasPrefix(opName, "!") {
				return &ir.UnaryExpr{Op: ir.UnaryNot, Arg: res, Type: schema.TypeBool}
			}
			return res
		case "^@":
			left := l.lowerExpr(ae.GetLexpr(), sc, allowAgg)
			right := l.lowerExpr(ae.GetRexpr(), sc, allowAgg)
			if left == nil || right == nil {
				return nil
			}
			return &ir.FuncExpr{Name: "starts_with", Args: []ir.Expr{left, right}, Type: schema.TypeBool, StrictNull: true}
		case "||":
			left := l.lowerExpr(ae.GetLexpr(), sc, allowAgg)
			right := l.lowerExpr(ae.GetRexpr(), sc, allowAgg)
			if left == nil || right == nil {
				return nil
			}
			recordUF(&l.profile, "str_concat")
			return &ir.FuncExpr{
				Name:       "str_concat",
				Args:       []ir.Expr{left, right},
				Type:       schema.TypeString,
				StrictNull: true,
			}
		case "->", "->>", "#>", "#>>", "@>", "<@", "?", "?|", "?&":
			left := l.lowerExpr(ae.GetLexpr(), sc, allowAgg)
			if left != nil && (opName == "#>" || opName == "#>>") {
				if path, ok := pgJSONPath(ae.GetRexpr()); ok {
					recordUF(&l.profile, "json_path")
					return jsonPath(left, path, opName == "#>>")
				}
			}
			right := l.lowerExpr(ae.GetRexpr(), sc, allowAgg)
			if left == nil || right == nil {
				return nil
			}
			if s := ae.GetRexpr().GetAConst().GetSval(); s != nil {
				right = jsonString(s.GetSval())
			}
			var ufName string
			retType := schema.TypeString
			switch opName {
			case "->":
				ufName = "json_get"
			case "->>":
				ufName = "json_get_text"
			case "#>":
				ufName = "json_path"
			case "#>>":
				ufName = "json_path_text"
			case "@>":
				ufName = "json_contains"
				retType = schema.TypeBool
			case "<@":
				ufName = "json_contained_by"
				retType = schema.TypeBool
			case "?":
				ufName = "json_has_key"
				retType = schema.TypeBool
			case "?|":
				ufName = "json_has_any_key"
				retType = schema.TypeBool
			case "?&":
				ufName = "json_has_all_keys"
				retType = schema.TypeBool
			}
			recordUF(&l.profile, ufName)
			return &ir.FuncExpr{
				Name:       ufName,
				Args:       []ir.Expr{left, right},
				Type:       retType,
				StrictNull: true,
			}
		}

		left := l.lowerExpr(ae.GetLexpr(), sc, allowAgg)
		right := l.lowerExpr(ae.GetRexpr(), sc, allowAgg)
		if left == nil || right == nil {
			return nil
		}
		if (opName == "+" || opName == "-") && (temporalType(left.ExprType()) || temporalType(right.ExprType())) {
			if opName == "+" && left.ExprType() == schema.TypeInt && right.ExprType() == schema.TypeDate {
				left, right = right, left
			}
			if left.ExprType() == schema.TypeDate && right.ExprType() == schema.TypeInt {
				return &ir.BinaryExpr{Op: ir.BinaryOp(opName), Left: left, Right: right, Type: schema.TypeDate}
			}
			if opName == "-" && left.ExprType() == schema.TypeDate && right.ExprType() == schema.TypeDate {
				return &ir.BinaryExpr{Op: ir.BinSub, Left: left, Right: right, Type: schema.TypeInt}
			}
			l.addBlocking(CodeUnsupportedOperator, CategoryUnsupported, opName, "unsupported temporal arithmetic", "")
			return nil
		}
		switch opName {
		case "+":
			return &ir.BinaryExpr{Op: ir.BinAdd, Left: left, Right: right, Type: promoteNumType(left.ExprType(), right.ExprType())}
		case "-":
			if l.isJSONB(left, sc) {
				recordUF(&l.profile, "jsonb_delete")
				return jsonDelete(left, right)
			}
			return &ir.BinaryExpr{Op: ir.BinSub, Left: left, Right: right, Type: promoteNumType(left.ExprType(), right.ExprType())}
		case "*":
			return &ir.BinaryExpr{Op: ir.BinMul, Left: left, Right: right, Type: promoteNumType(left.ExprType(), right.ExprType())}
		case "/":
			tp := promoteNumType(left.ExprType(), right.ExprType())
			if tp == schema.TypeFloat {
				l.profile.HasFloatOrAvg = true
			}
			return &ir.BinaryExpr{Op: ir.BinDiv, Left: left, Right: right, Type: tp}
		case "%":
			return &ir.BinaryExpr{Op: ir.BinMod, Left: left, Right: right, Type: promoteNumType(left.ExprType(), right.ExprType())}
		default:
			l.addBlocking(CodeUnsupportedOperator, CategoryUnsupported, opName,
				fmt.Sprintf("unsupported PostgreSQL binary operator %q", opName), "")
			return nil
		}
	}

	l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, ae.GetKind().String(),
		fmt.Sprintf("unsupported PostgreSQL expression kind %s", ae.GetKind().String()), "")
	return nil
}

func (l *pgLowerer) lowerPGFuncCall(fc *pg_query.FuncCall, sc *Scope, allowAgg bool) ir.Expr {
	parts := pgExtractStrings(fc.GetFuncname())
	if len(parts) > 1 && (len(parts) != 2 || parts[0] != "pg_catalog") {
		l.addBlocking(CodeUnsupportedFunction, CategoryUnsupported, "FUNC", "schema-qualified functions are not modeled", "")
		return nil
	}
	if len(parts) == 0 {
		l.addBlocking(CodeUnsupportedFunction, CategoryUnsupported, "FUNC", "empty function call", "")
		return nil
	}
	fn := strings.ToUpper(parts[len(parts)-1])

	if fc.GetOver() != nil {
		return l.lowerPGWindowFunc(fn, fc, sc, allowAgg)
	}
	if ir.IsCollection(collectionType(fn)) {
		return l.lowerPGCollection(fn, fc, sc, allowAgg)
	}
	if len(fc.GetAggOrder()) > 0 || fc.GetAggWithinGroup() {
		l.addBlocking(CodeUnsupportedAggregate, CategoryUnsupported, fn,
			fmt.Sprintf("ordered-set aggregate %s(... ORDER BY ...) is not supported by VeriEQL", fn), "")
		return nil
	}

	// Aggregates (with automatic semantics-preserving desugaring of FILTER (WHERE ...)).
	switch fn {
	case "COUNT", "SUM", "AVG", "MIN", "MAX", "BOOL_AND", "EVERY", "BOOL_OR":
		if !allowAgg {
			l.addBlocking(CodeInvalidGroupBy, CategorySchema, fn,
				fmt.Sprintf("aggregate function %s is not allowed in this clause", fn), "")
			return nil
		}
		if l.inAgg {
			l.addBlocking(CodeNestedAggregate, CategorySchema, fn,
				fmt.Sprintf("nested aggregate function %s(...) is invalid SQL", fn),
				"compute the inner aggregate in a CTE or derived table first")
			return nil
		}
		l.inAgg = true
		defer func() { l.inAgg = false }()

		var filterPred ir.Expr
		if fc.GetAggFilter() != nil {
			filterPred = l.lowerExpr(fc.GetAggFilter(), sc, false)
			if filterPred == nil {
				return nil
			}
		}
		wrapFilter := func(arg ir.Expr) ir.Expr {
			if filterPred == nil {
				return arg
			}
			return &ir.CaseExpr{
				Whens: []ir.CaseWhen{{Cond: filterPred, Result: arg}},
				Else:  nil,
				Type:  arg.ExprType(),
			}
		}

		if fn == "COUNT" {
			if fc.GetAggStar() {
				if fc.GetAggDistinct() {
					l.addBlocking(CodeSyntaxError, CategorySyntax, "COUNT", "COUNT(DISTINCT *) is invalid SQL", "")
					return nil
				}
				if filterPred != nil {
					// COUNT(*) FILTER (WHERE p) === COUNT(CASE WHEN p THEN 1 END)
					return &ir.AggExpr{
						Func: ir.AggCount,
						Arg:  wrapFilter(&ir.Literal{Type: schema.TypeInt, IntVal: 1}),
						Type: schema.TypeInt,
					}
				}
				return &ir.AggExpr{Func: ir.AggCount, Star: true, Type: schema.TypeInt}
			}
			if len(fc.GetArgs()) != 1 {
				l.addBlocking(CodeUnsupportedAggregate, CategoryUnsupported, "COUNT", "COUNT requires 1 argument", "")
				return nil
			}
			arg := l.lowerExpr(fc.GetArgs()[0], sc, false)
			if arg == nil {
				return nil
			}
			return &ir.AggExpr{Func: ir.AggCount, Arg: wrapFilter(arg), Distinct: fc.GetAggDistinct(), Type: schema.TypeInt}
		}

		if len(fc.GetArgs()) != 1 {
			l.addBlocking(CodeUnsupportedAggregate, CategoryUnsupported, fn, fmt.Sprintf("%s requires 1 argument", fn), "")
			return nil
		}
		arg := l.lowerExpr(fc.GetArgs()[0], sc, false)
		if arg == nil {
			return nil
		}
		arg = wrapFilter(arg)
		switch fn {
		case "SUM":
			tp := schema.TypeInt
			if arg.ExprType() == schema.TypeFloat {
				tp = schema.TypeFloat
				l.profile.HasFloatOrAvg = true
			}
			return &ir.AggExpr{Func: ir.AggSum, Arg: arg, Distinct: fc.GetAggDistinct(), Type: tp}
		case "AVG":
			l.profile.HasFloatOrAvg = true
			return &ir.AggExpr{Func: ir.AggAvg, Arg: arg, Distinct: fc.GetAggDistinct(), Type: schema.TypeFloat}
		case "MIN":
			return &ir.AggExpr{Func: ir.AggMin, Arg: arg, Type: arg.ExprType()}
		case "MAX":
			return &ir.AggExpr{Func: ir.AggMax, Arg: arg, Type: arg.ExprType()}
		case "BOOL_AND", "EVERY":
			return &ir.AggExpr{Func: ir.AggBoolAnd, Arg: arg, Type: schema.TypeBool}
		case "BOOL_OR":
			return &ir.AggExpr{Func: ir.AggBoolOr, Arg: arg, Type: schema.TypeBool}
		}

	case "STDDEV", "STDDEV_POP", "STDDEV_SAMP", "VARIANCE", "VAR_POP", "VAR_SAMP",
		"STRING_AGG", "JSON_OBJECT_AGG", "JSONB_OBJECT_AGG",
		"BIT_AND", "BIT_OR", "BIT_XOR", "PERCENTILE_CONT", "PERCENTILE_DISC", "MODE":
		l.addBlocking(CodeUnsupportedAggregate, CategoryUnsupported, fn,
			fmt.Sprintf("aggregate function %s is not supported by VeriEQL", fn),
			"only COUNT, SUM, AVG, MIN, MAX, BOOL_AND, BOOL_OR are modeled in SMT")
		return nil

	case "ABS":
		if len(fc.GetArgs()) != 1 {
			l.addBlocking(CodeSyntaxError, CategorySyntax, "ABS", "ABS requires 1 argument", "")
			return nil
		}
		arg := l.lowerExpr(fc.GetArgs()[0], sc, allowAgg)
		if arg == nil {
			return nil
		}
		return &ir.UnaryExpr{Op: ir.UnaryAbs, Arg: arg, Type: arg.ExprType()}

	case "ROUND":
		if len(fc.GetArgs()) < 1 || len(fc.GetArgs()) > 2 {
			l.addBlocking(CodeSyntaxError, CategorySyntax, "ROUND", "ROUND requires 1 or 2 arguments", "")
			return nil
		}
		arg := l.lowerExpr(fc.GetArgs()[0], sc, allowAgg)
		if arg == nil {
			return nil
		}
		scale := 0
		if len(fc.GetArgs()) == 2 {
			v, ok := pgExtractIntConst(fc.GetArgs()[1])
			if !ok {
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "ROUND", "ROUND scale must be an integer constant", "")
				return nil
			}
			scale = int(v)
		}
		l.profile.HasFloatOrAvg = true
		return &ir.RoundExpr{Arg: arg, Scale: scale, Type: schema.TypeFloat}

	case "MOD":
		if len(fc.GetArgs()) != 2 {
			l.addBlocking(CodeSyntaxError, CategorySyntax, "MOD", "MOD requires 2 arguments", "")
			return nil
		}
		a := l.lowerExpr(fc.GetArgs()[0], sc, allowAgg)
		b := l.lowerExpr(fc.GetArgs()[1], sc, allowAgg)
		if a == nil || b == nil {
			return nil
		}
		return &ir.BinaryExpr{Op: ir.BinMod, Left: a, Right: b, Type: promoteNumType(a.ExprType(), b.ExprType())}

	case "NULLIF":
		if len(fc.GetArgs()) != 2 {
			l.addBlocking(CodeSyntaxError, CategorySyntax, "NULLIF", "NULLIF requires 2 arguments", "")
			return nil
		}
		a := l.lowerExpr(fc.GetArgs()[0], sc, allowAgg)
		b := l.lowerExpr(fc.GetArgs()[1], sc, allowAgg)
		if a == nil || b == nil {
			return nil
		}
		return &ir.NullIfExpr{Left: a, Right: b, Type: a.ExprType()}

	case "CARDINALITY":
		if len(fc.GetArgs()) != 1 {
			l.addBlocking(CodeSyntaxError, CategorySyntax, "CARDINALITY", "CARDINALITY requires 1 argument", "")
			return nil
		}
		if isPGArrayConstructor(fc.GetArgs()[0]) {
			arr, _, ok := l.lowerPGArrayInput(fc.GetArgs()[0], sc)
			if !ok {
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, fn, "expected a one-dimensional array", "")
				return nil
			}
			return &ir.Literal{Type: schema.TypeInt, IntVal: int64(len(arr.Elements))}
		}
		if p := l.extractPGParam(fc.GetArgs()[0]); p != nil {
			return &ir.ArrayCardinalityExpr{
				ArrayParam:  p.Name,
				ElemType:    p.Type,
				BitWidth:    p.BitWidth,
				NullOnEmpty: false,
				Nullable:    p.Nullable,
			}
		}
		l.addBlocking(CodeUnsupportedFunction, CategoryUnsupported, "CARDINALITY",
			"CARDINALITY(...) only supports literal ARRAY[...] or array parameters ($1::T[])", "")
		return nil

	case "ARRAY_LENGTH":
		if len(fc.GetArgs()) != 2 {
			l.addBlocking(CodeSyntaxError, CategorySyntax, "ARRAY_LENGTH", "ARRAY_LENGTH requires 2 arguments", "")
			return nil
		}
		dim, ok := pgExtractIntConst(fc.GetArgs()[1])
		if !ok || dim != 1 {
			l.addBlocking(CodeUnsupportedFunction, CategoryUnsupported, "ARRAY_LENGTH",
				"ARRAY_LENGTH only supports dimension 1", "")
			return nil
		}
		if isPGArrayConstructor(fc.GetArgs()[0]) {
			arr, _, ok := l.lowerPGArrayInput(fc.GetArgs()[0], sc)
			if !ok {
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, fn, "expected a one-dimensional array", "")
				return nil
			}
			if len(arr.Elements) == 0 {
				return &ir.Literal{IsNull: true, Type: schema.TypeInt}
			}
			return &ir.Literal{Type: schema.TypeInt, IntVal: int64(len(arr.Elements))}
		}
		if p := l.extractPGParam(fc.GetArgs()[0]); p != nil {
			return &ir.ArrayCardinalityExpr{
				ArrayParam:  p.Name,
				ElemType:    p.Type,
				BitWidth:    p.BitWidth,
				NullOnEmpty: true,
				Nullable:    p.Nullable,
			}
		}
		l.addBlocking(CodeUnsupportedFunction, CategoryUnsupported, "ARRAY_LENGTH",
			"ARRAY_LENGTH(...) only supports literal ARRAY[...] or array parameters ($1::T[])", "")
		return nil

	default:
		if l.symbolicNow && (fn == "NOW" || fn == "TRANSACTION_TIMESTAMP") && len(fc.GetArgs()) == 0 {
			return symbolicClock(dialect.Postgres, false)
		}
		if isVolatileFunc(fn) {
			l.addBlocking(CodeNonDeterministicFunc, CategoryUnsupported, fn,
				fmt.Sprintf("non-deterministic/volatile PostgreSQL function %s() cannot be formally verified as equivalent", fn),
				"replace volatile time/random/UUID functions with explicit parameters or verify via Postgres runtime testing")
			return nil
		}
		if spec, ok := lookupDeterministicUF(dialect.Postgres, fn); ok {
			if fn == "TO_JSONB" && len(fc.GetArgs()) == 1 {
				if obj := l.jsonRow(fc.GetArgs()[0], sc); obj != nil {
					recordUF(&l.profile, "to_jsonb")
					return obj
				}
			}
			var args []ir.Expr
			for _, a := range fc.GetArgs() {
				ex := l.lowerExpr(a, sc, allowAgg)
				if ex == nil {
					return nil
				}
				if s := a.GetAConst().GetSval(); s != nil && strings.HasPrefix(fn, "JSON") {
					ex = jsonString(s.GetSval())
				}
				args = append(args, ex)
			}
			if (fn == "JSONB_BUILD_OBJECT" || fn == "JSON_BUILD_OBJECT") && invalidJSONKeys(args) {
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, fn, "JSON object keys must be non-NULL and paired with values", "")
				return nil
			}
			if expr, handled := lowerTemporalFunc(dialect.Postgres, fn, args); handled {
				if expr == nil {
					l.addBlocking(CodeUnsupportedFunction, CategoryUnsupported, fn, "unsupported temporal function arguments or time zone", "")
				}
				return expr
			}
			retType := spec.ReturnType
			// Preserve argument type for GREATEST / LEAST if known.
			if (fn == "GREATEST" || fn == "LEAST") && len(args) > 0 && args[0].ExprType() != schema.TypeUnknown {
				retType = args[0].ExprType()
			}
			recordUF(&l.profile, spec.CanonicalName)
			if ex := normalizeJSONCall(spec.CanonicalName, args); ex != nil {
				return ex
			}
			return &ir.FuncExpr{
				Name:       spec.CanonicalName,
				Args:       args,
				Type:       retType,
				StrictNull: spec.StrictNull,
			}
		}
		l.addBlocking(CodeUnsupportedFunction, CategoryUnsupported, fn,
			fmt.Sprintf("scalar function %s(...) is not modeled by VeriEQL SMT encoding", fn),
			"VeriEQL supports arithmetic, CASE, COALESCE, NULLIF, ABS, MOD, CAST, and standard deterministic scalar functions via uninterpreted functions")
		return nil
	}
	return nil
}

func (l *pgLowerer) lowerPGSubLink(sl *pg_query.SubLink, sc *Scope, allowAgg bool) ir.Expr {
	l.profile.HasSubqueries = true
	subSel := sl.GetSubselect().GetSelectStmt()
	if subSel == nil {
		l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "SUBQUERY", "unsupported subquery node", "")
		return nil
	}
	subQ := l.lowerSelect(subSel, sc)
	if subQ == nil {
		return nil
	}

	switch sl.GetSubLinkType() {
	case pg_query.SubLinkType_EXISTS_SUBLINK:
		return &ir.ExistsExpr{Subquery: subQ, Not: false}

	case pg_query.SubLinkType_ANY_SUBLINK, pg_query.SubLinkType_ALL_SUBLINK, pg_query.SubLinkType_ROWCOMPARE_SUBLINK:
		opName := strings.Join(pgExtractStrings(sl.GetOperName()), "")
		if opName == "" && sl.GetSubLinkType() == pg_query.SubLinkType_ANY_SUBLINK {
			opName = "=" // IN
		}
		return compareSubquery(l, &ir.InSubqueryExpr{
			Exprs: l.operands(sl.GetTestexpr(), sc, allowAgg), Subquery: subQ, Op: pgComparison(opName),
			All:    sl.GetSubLinkType() == pg_query.SubLinkType_ALL_SUBLINK,
			Single: sl.GetSubLinkType() == pg_query.SubLinkType_ROWCOMPARE_SUBLINK,
		})

	case pg_query.SubLinkType_EXPR_SUBLINK:
		if len(subQ.OutputAttrs()) != 1 {
			l.addBlocking(CodeSubqueryMultiColumn, CategorySchema, "SCALAR_SUBQUERY",
				fmt.Sprintf("scalar subquery must return exactly 1 column, got %d", len(subQ.OutputAttrs())), "")
			return nil
		}
		return &ir.ScalarSubqueryExpr{Subquery: subQ, Type: subQ.OutputAttrs()[0].Type}

	default:
		l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, sl.GetSubLinkType().String(),
			fmt.Sprintf("unsupported PostgreSQL subquery kind %s", sl.GetSubLinkType().String()), "")
		return nil
	}
}

func (l *pgLowerer) checkStringEq(left, right ir.Expr) {
	if left.ExprType() == schema.TypeString || right.ExprType() == schema.TypeString {
		l.profile.HasStringEquality = true
	}
}

func (l *pgLowerer) inspectCountThreshold(e ir.Expr) {
	if e == nil {
		return
	}
	switch n := e.(type) {
	case *ir.BinaryExpr:
		if n.Op == ir.BinAnd || n.Op == ir.BinOr {
			l.inspectCountThreshold(n.Left)
			l.inspectCountThreshold(n.Right)
			return
		}
		if isCountAgg(n.Left) {
			if lit, ok := n.Right.(*ir.Literal); ok && lit.Type == schema.TypeInt && lit.IntVal > l.profile.MaxCountThreshold {
				l.profile.MaxCountThreshold = lit.IntVal
			}
		} else if isCountAgg(n.Right) {
			if lit, ok := n.Left.(*ir.Literal); ok && lit.Type == schema.TypeInt && lit.IntVal > l.profile.MaxCountThreshold {
				l.profile.MaxCountThreshold = lit.IntVal
			}
		}
	case *ir.UnaryExpr:
		l.inspectCountThreshold(n.Arg)
	}
}

func pgExtractStrings(nodes []*pg_query.Node) []string {
	out := make([]string, 0, len(nodes))
	for _, n := range nodes {
		if s := n.GetString_(); s != nil {
			out = append(out, s.GetSval())
		}
	}
	return out
}

func pgHasStar(cr *pg_query.ColumnRef) bool {
	for _, f := range cr.GetFields() {
		if f.GetAStar() != nil {
			return true
		}
	}
	return false
}

func pgStarTable(cr *pg_query.ColumnRef) string {
	parts := pgExtractStrings(cr.GetFields())
	if len(parts) > 0 {
		return strings.ToLower(parts[len(parts)-1])
	}
	return ""
}

func pgExtractIntConst(n *pg_query.Node) (int64, bool) {
	if ac := n.GetAConst(); ac != nil && ac.GetIval() != nil {
		return int64(ac.GetIval().GetIval()), true
	}
	return 0, false
}

func (l *pgLowerer) unsupportedTypeName(tn *pg_query.TypeName) bool {
	parts := pgExtractStrings(tn.GetNames())
	// The parser inserts pg_catalog on built-in types such as INT.
	if len(parts) > 1 && (len(parts) != 2 || parts[0] != "pg_catalog") {
		l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "CAST", "schema-qualified types are not modeled", "")
		return true
	}
	return false
}

func pgExtractTypeName(tn *pg_query.TypeName) string {
	if tn == nil {
		return ""
	}
	parts := pgExtractStrings(tn.GetNames())
	if len(parts) == 2 && parts[0] == "pg_catalog" {
		return parts[1]
	}
	return strings.Join(parts, ".")
}

func pgIsLateralNode(n *pg_query.Node) bool {
	if n == nil {
		return false
	}
	if rs := n.GetRangeSubselect(); rs != nil {
		return rs.GetLateral()
	}
	// PostgreSQL table functions are implicitly lateral.
	return n.GetRangeFunction() != nil
}

// PG18 FRAMEOPTION_* bitmask constants from parsenodes.h.
const (
	pgFrameNonDefault              int32 = 0x00001
	pgFrameRange                   int32 = 0x00002
	pgFrameRows                    int32 = 0x00004
	pgFrameGroups                  int32 = 0x00008
	pgFrameBetween                 int32 = 0x00010
	pgFrameStartUnboundedPreceding int32 = 0x00020
	pgFrameEndUnboundedFollowing   int32 = 0x00100
	pgFrameStartCurrentRow         int32 = 0x00200
	pgFrameEndCurrentRow           int32 = 0x00400
	pgFrameStartOffsetPreceding    int32 = 0x00800
	pgFrameEndOffsetPreceding      int32 = 0x01000
	pgFrameStartOffsetFollowing    int32 = 0x02000
	pgFrameEndOffsetFollowing      int32 = 0x04000
	pgFrameExclusionMask           int32 = 0x08000 | 0x10000 | 0x20000
)

func (l *pgLowerer) lowerPGWindowFunc(fn string, fc *pg_query.FuncCall, sc *Scope, allowAgg bool) ir.Expr {
	if !allowAgg || sc.inWindow || l.inAgg {
		l.addBlocking(CodeWindowFunction, CategorySchema, fn,
			fmt.Sprintf("window function %s(...) OVER (...) is only allowed in SELECT and ORDER BY", fn),
			"compute window functions in a CTE or derived table before filtering in WHERE")
		return nil
	}
	if fc.GetAggDistinct() || len(fc.GetAggOrder()) != 0 || fc.GetAggWithinGroup() {
		l.addBlocking(CodeWindowFunction, CategoryUnsupported, fn, "DISTINCT and ordered arguments are not supported in window functions", "")
		return nil
	}
	sc.inWindow = true
	defer func() { sc.inWindow = false }()
	l.profile.HasWindowFunctions = true

	var offset int64
	var fallback ir.Expr
	var wf ir.WindowFunc
	var resType schema.DataType
	var arg ir.Expr
	var star bool

	var filterPred ir.Expr
	if fc.GetAggFilter() != nil {
		filterPred = l.lowerExpr(fc.GetAggFilter(), sc, false)
		if filterPred == nil {
			return nil
		}
	}
	wrapFilter := func(a ir.Expr) ir.Expr {
		if filterPred == nil {
			return a
		}
		return &ir.CaseExpr{
			Whens: []ir.CaseWhen{{Cond: filterPred, Result: a}},
			Type:  a.ExprType(),
		}
	}

	switch fn {
	case "ROW_NUMBER", "RANK", "DENSE_RANK", "LAG", "LEAD", "FIRST_VALUE", "LAST_VALUE":
		if filterPred != nil || fc.GetAggStar() {
			l.addBlocking(CodeWindowFunction, CategorySchema, fn, "FILTER and * require an aggregate window function", "")
			return nil
		}
	}
	switch fn {
	case "LAG", "LEAD", "FIRST_VALUE", "LAST_VALUE":
		args := fc.GetArgs()
		w, err := navigationArgs(fn, len(args), func(i int) ir.Expr { return l.lowerExpr(args[i], sc, true) },
			func() (int64, bool) { return pgExtractIntConst(args[1]) }, &l.profile)
		if err != nil {
			l.addBlocking(CodeWindowFunction, CategoryUnsupported, fn, err.Error(), "")
			return nil
		}
		if w == nil {
			return nil
		}
		wf, arg, resType, offset, fallback = w.Func, w.Arg, w.Type, w.Offset, w.Default
		l.issues = append(l.issues, windowTiesIssue(l.queryID, fn))
	case "ARRAY_AGG", "JSON_AGG", "JSONB_AGG":
		if len(fc.GetArgs()) != 1 || filterPred != nil || len(fc.GetAggOrder()) > 0 ||
			fc.GetAggDistinct() || fc.GetAggWithinGroup() || fc.GetFuncVariadic() {
			l.addBlocking(CodeWindowFunction, CategoryUnsupported, fn, "expected a single argument with ordering in OVER", "")
			return nil
		}
		wf, resType = ir.WindowFunc(fn), collectionType(fn)
		arg = l.lowerExpr(fc.GetArgs()[0], sc, false)
		if arg == nil {
			return nil
		}
	case "ROW_NUMBER":
		wf = ir.WinRowNumber
		resType = schema.TypeInt
		l.profile.HasRowNumber = true
	case "RANK":
		wf = ir.WinRank
		resType = schema.TypeInt
	case "DENSE_RANK":
		wf = ir.WinDenseRank
		resType = schema.TypeInt
	case "COUNT":
		wf = ir.WinCount
		resType = schema.TypeInt
		if fc.GetAggStar() {
			if filterPred != nil {
				arg = wrapFilter(&ir.Literal{Type: schema.TypeInt, IntVal: 1})
			} else {
				star = true
			}
		} else if len(fc.GetArgs()) == 1 {
			a := l.lowerExpr(fc.GetArgs()[0], sc, true)
			if a == nil {
				return nil
			}
			arg = wrapFilter(a)
		} else {
			l.addBlocking(CodeWindowFunction, CategorySchema, "COUNT", "COUNT OVER requires 0 (*) or 1 argument", "")
			return nil
		}
	case "SUM", "AVG", "MIN", "MAX":
		if len(fc.GetArgs()) != 1 {
			l.addBlocking(CodeWindowFunction, CategorySchema, fn, fmt.Sprintf("%s OVER requires 1 argument", fn), "")
			return nil
		}
		a := l.lowerExpr(fc.GetArgs()[0], sc, true)
		if a == nil {
			return nil
		}
		arg = wrapFilter(a)
		switch fn {
		case "SUM":
			wf = ir.WinSum
			resType = schema.TypeInt
			if arg.ExprType() == schema.TypeFloat {
				resType = schema.TypeFloat
				l.profile.HasFloatOrAvg = true
			}
		case "AVG":
			wf = ir.WinAvg
			resType = schema.TypeFloat
			l.profile.HasFloatOrAvg = true
		case "MIN":
			wf = ir.WinMin
			resType = arg.ExprType()
		case "MAX":
			wf = ir.WinMax
			resType = arg.ExprType()
		}
	default:
		l.addBlocking(CodeWindowFunction, CategoryUnsupported, fn,
			fmt.Sprintf("window function %s(...) OVER (...) is not supported by bounded VeriEQL encoding", fn),
			"supported window functions: ROW_NUMBER, RANK, DENSE_RANK, LAG, LEAD, FIRST_VALUE, LAST_VALUE, COUNT, SUM, AVG, MIN, MAX")
		return nil
	}

	wd := l.resolveWindow(fc.GetOver(), false)
	if wd == nil {
		return nil
	}
	partNodes := wd.GetPartitionClause()
	ordNodes := wd.GetOrderClause()
	frameOpts := wd.GetFrameOptions()
	startOff := wd.GetStartOffset()
	endOff := wd.GetEndOffset()

	var partBy []ir.Expr
	for _, pn := range partNodes {
		pe := l.lowerExpr(pn, sc, true)
		if pe == nil {
			return nil
		}
		partBy = append(partBy, pe)
	}

	var orderBy []ir.OrderKey
	for _, on := range ordNodes {
		sb := on.GetSortBy()
		if sb == nil {
			continue
		}
		if sb.GetSortbyDir() == pg_query.SortByDir_SORTBY_USING {
			l.addBlocking(CodeWindowFunction, CategoryUnsupported, fn, "window ORDER BY USING is not supported", "")
			return nil
		}
		desc := sb.GetSortbyDir() == pg_query.SortByDir_SORTBY_DESC
		nullsFirst := dialect.Postgres.DefaultNullsFirst(desc)
		switch sb.GetSortbyNulls() {
		case pg_query.SortByNulls_SORTBY_NULLS_FIRST:
			nullsFirst = true
		case pg_query.SortByNulls_SORTBY_NULLS_LAST:
			nullsFirst = false
		}
		oe := l.lowerExpr(sb.GetNode(), sc, true)
		if oe == nil {
			return nil
		}
		orderBy = append(orderBy, ir.OrderKey{Expr: oe, Desc: desc, NullsFirst: nullsFirst})
	}

	var frame *ir.WindowFrame
	if ir.IsCollection(resType) && (!validCollectionOrder(orderBy) || arg.ExprType() == schema.TypeUnknown) {
		l.addBlocking(CodeWindowFunction, CategoryUnsupported, fn, "collection windows require a typed argument and numeric or temporal ORDER BY", "")
		return nil
	}
	if frameOpts&pgFrameNonDefault != 0 {
		var ok bool
		frame, ok = l.lowerPGWindowFrame(frameOpts, startOff, endOff)
		if !ok {
			return nil
		}
	}

	return &ir.WindowExpr{
		Func:        wf,
		Arg:         arg,
		Offset:      offset,
		Default:     fallback,
		Star:        star,
		Distinct:    fc.GetAggDistinct(),
		PartitionBy: partBy,
		OrderBy:     orderBy,
		Frame:       frame,
		Type:        resType,
	}
}

func (l *pgLowerer) lowerPGWindowFrame(opts int32, startOff, endOff *pg_query.Node) (*ir.WindowFrame, bool) {
	if opts&pgFrameGroups != 0 {
		l.addBlocking(CodeWindowFunction, CategoryUnsupported, "GROUPS FRAME",
			"GROUPS window frame mode is not supported; use ROWS or RANGE", "")
		return nil, false
	}
	if opts&pgFrameExclusionMask != 0 {
		l.addBlocking(CodeWindowFunction, CategoryUnsupported, "WINDOW EXCLUDE",
			"window frame EXCLUDE clauses are not supported", "")
		return nil, false
	}

	mode := ir.FrameRange
	if opts&pgFrameRows != 0 {
		mode = ir.FrameRows
	}

	var startB ir.WindowBound
	switch {
	case opts&pgFrameStartUnboundedPreceding != 0:
		startB = ir.WindowBound{Kind: ir.BoundUnboundedPreceding}
	case opts&pgFrameStartCurrentRow != 0:
		startB = ir.WindowBound{Kind: ir.BoundCurrentRow}
	case opts&pgFrameStartOffsetPreceding != 0:
		v, ok := pgExtractIntConst(startOff)
		if !ok || v < 0 {
			l.addBlocking(CodeWindowFunction, CategoryUnsupported, "WINDOW FRAME",
				"window frame offset must be a non-negative integer constant", "")
			return nil, false
		}
		if mode == ir.FrameRange {
			l.addBlocking(CodeWindowFunction, CategoryUnsupported, "RANGE OFFSET",
				"RANGE with value offsets is not supported; use ROWS BETWEEN k PRECEDING AND m FOLLOWING", "")
			return nil, false
		}
		startB = ir.WindowBound{Kind: ir.BoundPreceding, Offset: v}
		l.profile.MaxWindowThreshold = max(l.profile.MaxWindowThreshold, addThreshold(v, 1))
	case opts&pgFrameStartOffsetFollowing != 0:
		v, ok := pgExtractIntConst(startOff)
		if !ok || v < 0 || mode == ir.FrameRange {
			l.addBlocking(CodeWindowFunction, CategoryUnsupported, "WINDOW FRAME",
				"window frame offset must be a non-negative integer constant in ROWS mode", "")
			return nil, false
		}
		startB = ir.WindowBound{Kind: ir.BoundFollowing, Offset: v}
		l.profile.MaxWindowThreshold = max(l.profile.MaxWindowThreshold, addThreshold(v, 1))
	default:
		startB = ir.WindowBound{Kind: ir.BoundUnboundedPreceding}
	}

	endB := ir.WindowBound{Kind: ir.BoundCurrentRow}
	if opts&pgFrameBetween != 0 {
		switch {
		case opts&pgFrameEndUnboundedFollowing != 0:
			endB = ir.WindowBound{Kind: ir.BoundUnboundedFollowing}
		case opts&pgFrameEndCurrentRow != 0:
			endB = ir.WindowBound{Kind: ir.BoundCurrentRow}
		case opts&pgFrameEndOffsetPreceding != 0:
			v, ok := pgExtractIntConst(endOff)
			if !ok || v < 0 || mode == ir.FrameRange {
				l.addBlocking(CodeWindowFunction, CategoryUnsupported, "WINDOW FRAME",
					"window frame offset must be a non-negative integer constant in ROWS mode", "")
				return nil, false
			}
			endB = ir.WindowBound{Kind: ir.BoundPreceding, Offset: v}
			l.profile.MaxWindowThreshold = max(l.profile.MaxWindowThreshold, addThreshold(v, 1))
		case opts&pgFrameEndOffsetFollowing != 0:
			v, ok := pgExtractIntConst(endOff)
			if !ok || v < 0 || mode == ir.FrameRange {
				l.addBlocking(CodeWindowFunction, CategoryUnsupported, "WINDOW FRAME",
					"window frame offset must be a non-negative integer constant in ROWS mode", "")
				return nil, false
			}
			endB = ir.WindowBound{Kind: ir.BoundFollowing, Offset: v}
			l.profile.MaxWindowThreshold = max(l.profile.MaxWindowThreshold, addThreshold(v, 1))
		}
	}

	return &ir.WindowFrame{Mode: mode, Start: startB, End: endB}, true
}
