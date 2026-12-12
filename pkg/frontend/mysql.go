package frontend

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	"github.com/pingcap/tidb/pkg/parser"
	"github.com/pingcap/tidb/pkg/parser/ast"
	"github.com/pingcap/tidb/pkg/parser/opcode"
	"github.com/pingcap/tidb/pkg/parser/test_driver"

	"eql/pkg/dialect"
	"eql/pkg/ir"
	"eql/pkg/schema"
)

type mysqlLowerer struct {
	queryID      string
	schema       *schema.Schema
	profile      QueryProfile
	issues       []Issue
	inAgg        bool
	namedWindows map[string]*ast.WindowSpec
	paramMeta    map[int]ParamMeta
	paramSeq     int
	params       []*ir.ParamRef
}

func analyzeMySQL(queryID, sql string, s *schema.Schema) *SingleAnalysis {
	l := &mysqlLowerer{
		queryID: queryID,
		schema:  s,
	}
	trimmed := strings.TrimSpace(sql)
	if trimmed == "" {
		l.addBlocking(CodeEmptyQuery, CategorySyntax, "", "empty SQL query", "provide a valid MySQL SELECT query")
		return l.finish(nil)
	}

	rewritten, pmeta := PreprocessParams(dialect.MySQL, trimmed)
	l.paramMeta = pmeta

	p := parser.New()
	stmts, _, err := p.Parse(rewritten, "", "")
	if err != nil {
		l.addBlocking(CodeSyntaxError, CategorySyntax, "mysql_syntax",
			fmt.Sprintf("MySQL syntax error: %s", err.Error()),
			"fix the MySQL syntax error before retrying equivalence verification")
		return l.finish(nil)
	}
	if len(stmts) == 0 {
		l.addBlocking(CodeEmptyQuery, CategorySyntax, "", "no SQL statement found", "provide a MySQL SELECT query")
		return l.finish(nil)
	}
	if len(stmts) > 1 {
		l.addBlocking(CodeMultipleStatements, CategorySyntax, "multi_statement",
			fmt.Sprintf("expected a single SELECT statement, got %d statements", len(stmts)),
			"pass exactly one read-only SELECT query per input")
		return l.finish(nil)
	}

	assignMySQLParamOrders(stmts[0])

	rootScope := NewRootScope(s)
	var q ir.Query
	switch st := stmts[0].(type) {
	case *ast.SelectStmt:
		q = l.lowerSelect(st, rootScope)
	case *ast.SetOprStmt:
		q = l.lowerSetOpr(st, rootScope)
	default:
		l.addBlocking(CodeNonQueryStatement, CategorySyntax, fmt.Sprintf("%T", st),
			"only read-only SELECT / set-operation queries are supported for equivalence checking",
			"provide a SELECT query (DML/DDL statements are rejected for safety)")
		return l.finish(nil)
	}

	if q != nil {
		l.profile.OutputColumns = len(q.OutputAttrs())
		l.profile.HasOrderBy = ir.HasTopLevelOrder(q)
		l.profile.HasLimit = ir.HasTopLevelLimit(q)
	}
	return l.finish(q)
}

func (l *mysqlLowerer) finish(q ir.Query) *SingleAnalysis {
	return &SingleAnalysis{
		QueryID:    l.queryID,
		IR:         q,
		Profile:    l.profile,
		Issues:     l.issues,
		Parameters: parameters(l.params),
	}
}

func (l *mysqlLowerer) addBlocking(code DiagnosticCode, cat Category, feature, msg, hint string) {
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

func (l *mysqlLowerer) addCaveat(code DiagnosticCode, cat Category, feature, msg, hint string) {
	l.issues = append(l.issues, Issue{
		Code:     code,
		Severity: SeverityCaveat,
		Category: cat,
		Query:    l.queryID,
		Feature:  feature,
		Message:  msg,
		Hint:     hint,
	})
}

func (l *mysqlLowerer) recordTable(name string) {
	lower := strings.ToLower(name)
	if !slices.Contains(l.profile.TablesReferenced, lower) {
		l.profile.TablesReferenced = append(l.profile.TablesReferenced, lower)
	}
}

func (l *mysqlLowerer) lowerWithClause(wc *ast.WithClause, sc *Scope) ([]ir.CTE, *Scope) {
	if wc == nil {
		return nil, sc
	}
	l.profile.HasCTEs = true
	if wc.IsRecursive {
		l.addBlocking(CodeRecursiveCTE, CategoryUnsupported, "WITH RECURSIVE",
			"recursive CTEs are not supported by bounded VeriEQL encoding",
			"verify recursive queries using fixed-depth unrolling or DB-level testing")
		return nil, sc
	}
	nextScope := sc.Child()
	// Copy current scope attrs only if needed; CTEs do not see outer FROM attrs.
	nextScope.Outer = sc.Outer

	var ctes []ir.CTE
	for _, cte := range wc.CTEs {
		if cte.IsRecursive {
			l.addBlocking(CodeRecursiveCTE, CategoryUnsupported, "WITH RECURSIVE",
				fmt.Sprintf("recursive CTE %q is not supported", cte.Name.O),
				"bounded SMT verification does not support recursive CTEs")
			return nil, sc
		}
		var subQ ir.Query
		switch sq := cte.Query.Query.(type) {
		case *ast.SelectStmt:
			subQ = l.lowerSelect(sq, nextScope)
		case *ast.SetOprStmt:
			subQ = l.lowerSetOpr(sq, nextScope)
		default:
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "CTE",
				fmt.Sprintf("unsupported CTE body in %q", cte.Name.O), "")
			return nil, sc
		}
		if subQ == nil {
			return nil, sc
		}
		cteName := strings.ToLower(cte.Name.O)
		attrs := make([]ir.Attr, len(subQ.OutputAttrs()))
		copy(attrs, subQ.OutputAttrs())
		if len(cte.ColNameList) > 0 {
			if len(cte.ColNameList) != len(attrs) {
				l.addBlocking(CodeColumnCountMismatch, CategorySchema, "CTE",
					fmt.Sprintf("CTE %q specifies %d column names but query returns %d columns",
						cte.Name.O, len(cte.ColNameList), len(attrs)),
					"match CTE column alias list length to SELECT output columns")
				return nil, sc
			}
			for i, cn := range cte.ColNameList {
				attrs[i].Name = strings.ToLower(cn.O)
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

func (l *mysqlLowerer) lowerSetOpr(st *ast.SetOprStmt, parentScope *Scope) ir.Query {
	l.profile.HasSetOps = true
	ctes, sc := l.lowerWithClause(st.With, parentScope)
	if l.hasBlocking() {
		return nil
	}

	if st.SelectList == nil || len(st.SelectList.Selects) == 0 {
		l.addBlocking(CodeSyntaxError, CategorySyntax, "SET_OP", "empty set operation", "")
		return nil
	}

	var cur ir.Query
	for i, node := range st.SelectList.Selects {
		var branch ir.Query
		var setOp *ast.SetOprType
		switch bn := node.(type) {
		case *ast.SelectStmt:
			setOp = bn.AfterSetOperator
			branch = l.lowerSelect(bn, sc)
		case *ast.SetOprSelectList:
			setOp = bn.AfterSetOperator
			branch = l.lowerSetOpr(&ast.SetOprStmt{SelectList: bn}, sc)
		default:
			l.addBlocking(CodeUnsupportedOperator, CategoryUnsupported, "SET_OP",
				fmt.Sprintf("unsupported set operation branch %T", node), "")
			return nil
		}
		if branch == nil {
			return nil
		}
		if i == 0 {
			cur = branch
			continue
		}
		if len(cur.OutputAttrs()) != len(branch.OutputAttrs()) {
			l.addBlocking(CodeColumnCountMismatch, CategorySchema, "SET_OP",
				fmt.Sprintf("set operation branch column count mismatch (%d vs %d)",
					len(cur.OutputAttrs()), len(branch.OutputAttrs())),
				"ensure all UNION/INTERSECT/EXCEPT branches project the same number of columns")
			return nil
		}
		op := mapMySQLSetOp(setOp)
		cur = &ir.SetOp{
			Op:    op,
			Left:  cur,
			Right: branch,
			Attrs: cur.OutputAttrs(),
		}
	}

	// Top-level ORDER BY and LIMIT on SetOprStmt.
	if st.OrderBy != nil {
		outScope := sc.Child()
		outScope.Attrs = cur.OutputAttrs()
		cur = l.lowerOrderBy(st.OrderBy, cur, outScope, nil)
		if cur == nil {
			return nil
		}
	}
	if st.Limit != nil {
		cur = l.lowerLimit(st.Limit, cur)
		if cur == nil {
			return nil
		}
	}
	if len(ctes) > 0 {
		return &ir.With{CTEs: ctes, Main: cur}
	}
	return cur
}

func mapMySQLSetOp(op *ast.SetOprType) ir.SetOpType {
	if op == nil {
		return ir.SetUnion
	}
	switch *op {
	case ast.Union:
		return ir.SetUnion
	case ast.UnionAll:
		return ir.SetUnionAll
	case ast.Intersect:
		return ir.SetIntersect
	case ast.IntersectAll:
		return ir.SetIntersectAll
	case ast.Except:
		return ir.SetExcept
	case ast.ExceptAll:
		return ir.SetExceptAll
	default:
		return ir.SetUnion
	}
}

func (l *mysqlLowerer) lowerSelect(st *ast.SelectStmt, parentScope *Scope) ir.Query {
	ctes, baseScope := l.lowerWithClause(st.With, parentScope)
	if l.hasBlocking() {
		return nil
	}

	if st.LockInfo != nil && st.LockInfo.LockType != ast.SelectLockNone {
		l.addBlocking(CodeLockingClause, CategoryUnsupported, "FOR UPDATE / LOCK",
			"row-locking clauses (FOR UPDATE / FOR SHARE / LOCK IN SHARE MODE) are not supported",
			"remove locking clauses when verifying logical query equivalence")
		return nil
	}
	if st.SelectIntoOpt != nil {
		l.addBlocking(CodeSelectInto, CategoryUnsupported, "SELECT INTO",
			"SELECT ... INTO is not supported",
			"remove the INTO clause to verify the underlying SELECT query")
		return nil
	}
	prevWin := l.namedWindows
	defer func() { l.namedWindows = prevWin }()
	if len(st.WindowSpecs) > 0 {
		l.namedWindows = make(map[string]*ast.WindowSpec, len(st.WindowSpecs))
		for i := range st.WindowSpecs {
			ws := &st.WindowSpecs[i]
			if ws.Name.L != "" {
				if l.namedWindows[ws.Name.L] != nil {
					l.addBlocking(CodeSyntaxError, CategorySchema, "WINDOW", fmt.Sprintf("duplicate window %q", ws.Name.O), "")
					return nil
				}
				l.namedWindows[ws.Name.L] = ws
			}
		}
		for i := range st.WindowSpecs {
			if l.resolveWindow(&ast.WindowSpec{Name: st.WindowSpecs[i].Name, OnlyAlias: true}) == nil {
				return nil
			}
		}
	} else {
		l.namedWindows = nil
	}
	if st.Kind == ast.SelectStmtKindValues {
		l.addBlocking(CodeUnsupportedOperator, CategoryUnsupported, "VALUES",
			"standalone MySQL VALUES ROW(...) statements are not supported",
			"use a SELECT query against schema tables")
		return nil
	}
	// Build child scope for this SELECT block.
	sc := baseScope.Child()
	var fromQ ir.Query
	if st.From == nil || st.From.TableRefs == nil {
		// SELECT without FROM evaluates against a single 0-column row.
		fromQ = &ir.Values{Rows: [][]ir.Expr{{}}, Attrs: nil}
	} else {
		fromQ = l.lowerJoin(st.From.TableRefs, sc)
		if fromQ == nil {
			return nil
		}
	}
	sc.Attrs = fromQ.OutputAttrs()
	for _, a := range sc.Attrs {
		if a.Type == schema.TypeTimestamp {
			l.profile.HasTimestampColumn = true
		}
	}

	// WHERE clause.
	cur := fromQ
	if st.Where != nil {
		pred := l.lowerExpr(st.Where, sc, false)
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

	// Expand SELECT list (handling * and t.*) & detect aggregates.
	if st.Fields == nil || len(st.Fields.Fields) == 0 {
		l.addBlocking(CodeSyntaxError, CategorySyntax, "SELECT", "empty SELECT projection list", "")
		return nil
	}
	var items []ir.ProjectItem
	hasAgg := false
	for idx, f := range st.Fields.Fields {
		if f.WildCard != nil {
			tblFilter := strings.ToLower(f.WildCard.Table.O)
			matched := false
			for i, a := range sc.Attrs {
				if tblFilter != "" && a.Table != tblFilter {
					continue
				}
				matched = true
				items = append(items, ir.ProjectItem{
					Expr:  &ir.ColRef{Index: i, Table: a.Table, Name: a.Name, Type: a.Type},
					Alias: a.Name,
					Type:  a.Type,
				})
			}
			if !matched {
				l.addBlocking(CodeUnknownTable, CategorySchema, "SELECT *",
					fmt.Sprintf("wildcard %s.* does not match any table in FROM", f.WildCard.Table.O),
					"check table aliases in FROM")
				return nil
			}
			continue
		}
		expr := l.lowerExpr(f.Expr, sc, true)
		if expr == nil {
			return nil
		}
		if ContainsAgg(expr) {
			hasAgg = true
		}
		alias := strings.ToLower(f.AsName.O)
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
			Label: f.AsName.O,
			Type:  expr.ExprType(),
		})
	}

	// GROUP BY / HAVING / Aggregation / Projection + ORDER BY (supporting non-projected sort keys).
	hasGroupBy := st.GroupBy != nil && len(st.GroupBy.Items) > 0
	if st.GroupBy != nil && st.GroupBy.Rollup {
		l.addBlocking(CodeGroupingSets, CategoryUnsupported, "WITH ROLLUP",
			"GROUP BY ... WITH ROLLUP is not supported by VeriEQL",
			"expand ROLLUP into explicit UNION ALL of GROUP BY queries")
		return nil
	}
	hasHaving := st.Having != nil && st.Having.Expr != nil
	isAggQuery := hasGroupBy || hasAgg || hasHaving
	origProjCount := len(items)

	var groupExprs, allowed []ir.Expr
	var havingExpr ir.Expr
	if isAggQuery {
		l.profile.HasAggregates = true
		if hasGroupBy {
			for _, gi := range st.GroupBy.Items {
				ge := l.lowerGroupOrOrderExpr(gi.Expr, sc, items, false)
				if ge == nil {
					return nil
				}
				if ContainsAgg(ge) {
					l.addBlocking(CodeInvalidGroupBy, CategorySchema, "GROUP BY",
						"aggregate functions cannot appear in GROUP BY", "")
					return nil
				}
				groupExprs = append(groupExprs, ge)
			}
		}

		// Validate ONLY_FULL_GROUP_BY (VeriEQL Paper §3.2).
		allowed = append(slices.Clone(groupExprs), sc.groupDependencies(fromQ, groupExprs, dialect.MySQL)...)
		for _, it := range items {
			if bad, ok := ValidateGroupByExpr(it.Expr, allowed); !ok {
				l.addBlocking(CodeInvalidGroupBy, CategorySchema, "GROUP BY",
					fmt.Sprintf("non-aggregated column %q in SELECT is not in GROUP BY (ONLY_FULL_GROUP_BY)", bad),
					"add the column to GROUP BY or wrap it in an aggregate function")
				return nil
			}
		}

		if hasHaving {
			havingExpr = l.lowerExpr(st.Having.Expr, sc, true)
			if havingExpr == nil {
				return nil
			}
			if bad, ok := ValidateGroupByExpr(havingExpr, allowed); !ok {
				l.addBlocking(CodeInvalidGroupBy, CategorySchema, "HAVING",
					fmt.Sprintf("non-aggregated column %q in HAVING is not in GROUP BY", bad),
					"add the column to GROUP BY or aggregate it in HAVING")
				return nil
			}
			l.inspectCountThreshold(havingExpr)
		}
	}

	var sortKeys []ir.OrderKey
	if st.OrderBy != nil && len(st.OrderBy.Items) > 0 {
		for idx, oi := range st.OrderBy.Items {
			var keyRef *ir.ColRef
			if pos, ok := oi.Expr.(*ast.PositionExpr); ok {
				if pos.N < 1 || pos.N > origProjCount {
					l.addBlocking(CodeSyntaxError, CategorySchema, "ORDER BY",
						fmt.Sprintf("ORDER BY positional index %d is out of range (1..%d)", pos.N, origProjCount), "")
					return nil
				}
				it := items[pos.N-1]
				keyRef = &ir.ColRef{Index: pos.N - 1, Name: it.Alias, Type: it.Type}
			} else if v, ok := extractMySQLIntLit(oi.Expr); ok {
				if v < 1 || int(v) > origProjCount {
					l.addBlocking(CodeSyntaxError, CategorySchema, "ORDER BY",
						fmt.Sprintf("ORDER BY positional index %d is out of range (1..%d)", v, origProjCount), "")
					return nil
				}
				it := items[v-1]
				keyRef = &ir.ColRef{Index: int(v - 1), Name: it.Alias, Type: it.Type}
			}
			if keyRef == nil {
				if cn, ok := oi.Expr.(*ast.ColumnNameExpr); ok && cn.Name.Table.L == "" {
					want := cn.Name.Name.L
					for i := 0; i < origProjCount; i++ {
						if items[i].Alias == want {
							keyRef = &ir.ColRef{Index: i, Name: items[i].Alias, Type: items[i].Type}
							break
						}
					}
				}
			}
			if keyRef == nil {
				if st.Distinct {
					l.addBlocking(CodeInvalidGroupBy, CategorySchema, "ORDER BY",
						"for SELECT DISTINCT, ORDER BY expressions must appear in the select list", "")
					return nil
				}
				expr := l.lowerExpr(oi.Expr, sc, isAggQuery)
				if expr == nil {
					return nil
				}
				if isAggQuery {
					if bad, ok := ValidateGroupByExpr(expr, allowed); !ok {
						l.addBlocking(CodeInvalidGroupBy, CategorySchema, "ORDER BY",
							fmt.Sprintf("non-aggregated column %q in ORDER BY is not in GROUP BY", bad), "")
						return nil
					}
				}
				hiddenIdx := len(items)
				alias := fmt.Sprintf("__ord_%d", idx)
				items = append(items, ir.ProjectItem{Expr: expr, Alias: alias, Type: expr.ExprType()})
				keyRef = &ir.ColRef{Index: hiddenIdx, Name: alias, Type: expr.ExprType()}
			}
			sortKeys = append(sortKeys, ir.OrderKey{
				Expr:       keyRef,
				Desc:       oi.Desc,
				NullsFirst: dialect.MySQL.DefaultNullsFirst(oi.Desc),
			})
		}
	}

	outAttrs := projectAttrs(items, sc.Attrs)
	if isAggQuery {
		cur = &ir.Aggregate{
			Input:    cur,
			GroupBy:  groupExprs,
			Having:   havingExpr,
			Items:    items,
			Distinct: st.Distinct,
			Attrs:    outAttrs,
		}
	} else {
		cur = &ir.Project{
			Input:    cur,
			Items:    items,
			Distinct: st.Distinct,
			Attrs:    outAttrs,
		}
	}

	if len(sortKeys) > 0 {
		cur = &ir.Sort{Input: cur, Keys: sortKeys}
	}

	// LIMIT / OFFSET.
	if st.Limit != nil {
		cur = l.lowerLimit(st.Limit, cur)
		if cur == nil {
			return nil
		}
	}

	if len(items) > origProjCount {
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

func (l *mysqlLowerer) lowerJoin(j *ast.Join, sc *Scope) ir.Query {
	if j == nil {
		return nil
	}
	leftQ := l.lowerResultSetNode(j.Left, sc)
	if leftQ == nil {
		return nil
	}
	if j.Right == nil {
		return leftQ
	}
	isLat := false
	if ts, ok := j.Right.(*ast.TableSource); ok && ts.Lateral {
		isLat = true
		l.profile.HasCorrelatedSubq = true
	}
	rightScope := sc
	if isLat {
		rightScope = sc.Child()
		rightScope.Attrs = leftQ.OutputAttrs()
	}
	rightQ := l.lowerResultSetNode(j.Right, rightScope)
	if rightQ == nil {
		return nil
	}

	var jt ir.JoinType
	switch j.Tp {
	case ast.CrossJoin:
		if j.On != nil || len(j.Using) > 0 || j.NaturalJoin {
			jt = ir.JoinInner
		} else {
			jt = ir.JoinCross
		}
	case ast.LeftJoin:
		jt = ir.JoinLeft
		l.profile.HasOuterJoin = true
	case ast.RightJoin:
		if isLat {
			l.addBlocking(CodeLateralJoin, CategoryUnsupported, "RIGHT LATERAL",
				"RIGHT JOIN LATERAL is invalid in MySQL", "")
			return nil
		}
		jt = ir.JoinRight
		l.profile.HasOuterJoin = true
	default:
		jt = ir.JoinInner
	}

	leftAttrs := leftQ.OutputAttrs()
	rightAttrs := rightQ.OutputAttrs()
	combined := make([]ir.Attr, 0, len(leftAttrs)+len(rightAttrs))
	for _, a := range leftAttrs {
		if jt == ir.JoinRight || jt == ir.JoinFull {
			a.Nullable = true
		}
		combined = append(combined, a)
	}
	for _, a := range rightAttrs {
		if jt == ir.JoinLeft || jt == ir.JoinFull {
			a.Nullable = true
		}
		combined = append(combined, a)
	}

	joinScope := sc.Child()
	joinScope.Attrs = combined

	var onExpr ir.Expr
	if j.NaturalJoin {
		onExpr = buildNaturalJoinPred(leftAttrs, rightAttrs)
	} else if len(j.Using) > 0 {
		var errMsg string
		onExpr, errMsg = buildUsingPred(leftAttrs, rightAttrs, extractMySQLColNames(j.Using))
		if errMsg != "" {
			l.addBlocking(CodeUnknownColumn, CategorySchema, "JOIN USING", errMsg, "verify column names in USING(...)")
			return nil
		}
	} else if j.On != nil && j.On.Expr != nil {
		onExpr = l.lowerExpr(j.On.Expr, joinScope, false)
		if onExpr == nil {
			return nil
		}
	}

	return &ir.Join{
		Type:    jt,
		Left:    leftQ,
		Right:   rightQ,
		On:      onExpr,
		Lateral: isLat,
		Attrs:   combined,
	}
}

func (l *mysqlLowerer) lowerResultSetNode(n ast.ResultSetNode, sc *Scope) ir.Query {
	switch node := n.(type) {
	case *ast.Join:
		return l.lowerJoin(node, sc)
	case *ast.TableSource:
		alias := strings.ToLower(node.AsName.O)
		switch src := node.Source.(type) {
		case *ast.TableName:
			tblName := strings.ToLower(src.Name.O)
			attrs, ok := sc.LookupTable(tblName)
			if !ok {
				l.addBlocking(CodeUnknownTable, CategorySchema, "FROM",
					fmt.Sprintf("unknown table %q (not found in schema or CTEs)", src.Name.O),
					"provide CREATE TABLE DDL or JSON schema containing all referenced tables")
				return nil
			}
			if _, isCTE := sc.CTEs[tblName]; !isCTE {
				l.recordTable(tblName)
			}
			if alias == "" {
				alias = tblName
			}
			for i := range attrs {
				attrs[i].Table = alias
			}
			return &ir.Scan{Table: tblName, Alias: alias, Attrs: attrs}
		case *ast.SelectStmt:
			l.profile.HasSubqueries = true
			sub := l.lowerSelect(src, sc)
			if sub == nil {
				return nil
			}
			return renameSubquery(sub, alias)
		case *ast.SetOprStmt:
			l.profile.HasSubqueries = true
			sub := l.lowerSetOpr(src, sc)
			if sub == nil {
				return nil
			}
			return renameSubquery(sub, alias)
		default:
			l.addBlocking(CodeUnsupportedOperator, CategoryUnsupported, "FROM",
				fmt.Sprintf("unsupported FROM table source %T", src), "")
			return nil
		}
	default:
		l.addBlocking(CodeUnsupportedOperator, CategoryUnsupported, "FROM",
			fmt.Sprintf("unsupported FROM node %T", n), "")
		return nil
	}
}

func (l *mysqlLowerer) lowerOrderBy(ob *ast.OrderByClause, input ir.Query, outScope *Scope, projItems []ir.ProjectItem) ir.Query {
	var keys []ir.OrderKey
	for _, item := range ob.Items {
		ke := l.lowerGroupOrOrderExpr(item.Expr, outScope, projItems, true)
		if ke == nil {
			return nil
		}
		keys = append(keys, ir.OrderKey{
			Expr:       ke,
			Desc:       item.Desc,
			NullsFirst: dialect.MySQL.DefaultNullsFirst(item.Desc),
		})
	}
	return &ir.Sort{Input: input, Keys: keys}
}

func (l *mysqlLowerer) lowerLimit(lim *ast.Limit, input ir.Query) ir.Query {
	var countPtr *int64
	var countExpr ir.Expr
	var offset int64
	var offsetExpr ir.Expr
	// Note: in MySQL syntax `LIMIT offset, count`, Offset appears before Count in SQL text,
	// whereas in `LIMIT count OFFSET offset`, Count appears first. Handle parameter order cleanly.
	if lim.Offset != nil {
		if v, ok := extractMySQLIntLit(lim.Offset); ok {
			if v < 0 {
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "OFFSET",
					"OFFSET must be non-negative", "")
				return nil
			}
			offset = v
		} else if pm, ok := lim.Offset.(*test_driver.ParamMarkerExpr); ok {
			p := l.makeMySQLParamRef(pm)
			p.Type = schema.TypeInt
			offsetExpr = p
			l.profile.HasSymbolicLimit = true
		} else {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "OFFSET",
				"OFFSET must be a non-negative integer constant or query parameter", "")
			return nil
		}
	}
	if lim.Count != nil {
		if v, ok := extractMySQLIntLit(lim.Count); ok {
			if v < 0 {
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "LIMIT",
					"LIMIT count must be non-negative", "")
				return nil
			}
			countPtr = &v
		} else if pm, ok := lim.Count.(*test_driver.ParamMarkerExpr); ok {
			p := l.makeMySQLParamRef(pm)
			p.Type = schema.TypeInt
			countExpr = p
			l.profile.HasSymbolicLimit = true
		} else {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "LIMIT",
				"LIMIT count must be a non-negative integer constant or query parameter", "")
			return nil
		}
	}
	total := offset
	if countPtr != nil {
		total += *countPtr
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

func (l *mysqlLowerer) makeMySQLParamRef(pm *test_driver.ParamMarkerExpr) (ref *ir.ParamRef) {
	defer func() { l.params = append(l.params, ref) }()
	l.paramSeq++
	idx := l.paramSeq
	if pm != nil && pm.Order > 0 {
		idx = pm.Order
	}
	l.profile.HasSymbolicParams = true
	if m, ok := l.paramMeta[idx]; ok {
		return &ir.ParamRef{
			Name:     m.Name,
			Index:    idx,
			Type:     schema.TypeUnknown,
			Nullable: m.Nullable,
			IsArray:  m.IsArray,
		}
	}
	return &ir.ParamRef{
		Name:     fmt.Sprintf("$%d", idx),
		Index:    idx,
		Type:     schema.TypeUnknown,
		Nullable: true,
	}
}

type mysqlParamCollector struct {
	markers []*test_driver.ParamMarkerExpr
}

func (c *mysqlParamCollector) Enter(n ast.Node) (ast.Node, bool) {
	if pm, ok := n.(*test_driver.ParamMarkerExpr); ok {
		c.markers = append(c.markers, pm)
	}
	return n, false
}

func (c *mysqlParamCollector) Leave(n ast.Node) (ast.Node, bool) {
	return n, true
}

// assignMySQLParamOrders assigns 1-based SQL source-order indices to every '?'
// ParamMarkerExpr in stmt based on byte Offset, independent of AST lowering order.
func assignMySQLParamOrders(stmt ast.StmtNode) {
	col := &mysqlParamCollector{}
	stmt.Accept(col)
	slices.SortFunc(col.markers, func(a, b *test_driver.ParamMarkerExpr) int {
		if a.Offset < b.Offset {
			return -1
		}
		if a.Offset > b.Offset {
			return 1
		}
		return 0
	})
	for i, pm := range col.markers {
		pm.Order = i + 1
	}
}

func (l *mysqlLowerer) lowerGroupOrOrderExpr(e ast.ExprNode, sc *Scope, projItems []ir.ProjectItem, isOrderBy bool) ir.Expr {
	// Handle ordinal positional reference (`GROUP BY 1` or `ORDER BY 2 DESC`).
	if pos, ok := extractMySQLIntLit(e); ok {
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
	// Handle alias reference in GROUP BY (MySQL allows SELECT alias in GROUP BY).
	if !isOrderBy {
		if col, ok := e.(*ast.ColumnNameExpr); ok && col.Name.Table.O == "" {
			res := sc.ResolveColumn("", col.Name.Name.O)
			if res.NotFound {
				want := strings.ToLower(col.Name.Name.O)
				for _, it := range projItems {
					if it.Alias == want {
						return it.Expr
					}
				}
			}
		}
	}
	return l.lowerExpr(e, sc, isOrderBy)
}

func (l *mysqlLowerer) lowerExpr(e ast.ExprNode, sc *Scope, allowAgg bool) ir.Expr {
	if e == nil {
		return nil
	}
	switch n := e.(type) {
	case *ast.ParenthesesExpr:
		return l.lowerExpr(n.Expr, sc, allowAgg)

	case *ast.ColumnNameExpr:
		tbl := n.Name.Table.O
		col := n.Name.Name.O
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

	case *test_driver.ValueExpr:
		return lowerMySQLValue(n)

	case *test_driver.ParamMarkerExpr:
		return l.makeMySQLParamRef(n)

	case *ast.TimeUnitExpr:
		return &ir.Literal{Type: schema.TypeString, StrVal: strings.ToUpper(n.Unit.String())}

	case *ast.UnaryOperationExpr:
		arg := l.lowerExpr(n.V, sc, allowAgg)
		if arg == nil {
			return nil
		}
		switch n.Op {
		case opcode.Plus:
			return arg
		case opcode.Minus:
			if lit, ok := arg.(*ir.Literal); ok && lit.Type == schema.TypeInt && lit.Exact != "" {
				if i, err := strconv.ParseInt("-"+lit.Exact, 10, 64); err == nil {
					return &ir.Literal{Type: schema.TypeInt, IntVal: i}
				}
				return &ir.Literal{Type: schema.TypeFloat, Exact: "-" + lit.Exact}
			}
			return &ir.UnaryExpr{Op: ir.UnaryNeg, Arg: arg, Type: arg.ExprType()}
		case opcode.Not, opcode.Not2:
			return &ir.UnaryExpr{Op: ir.UnaryNot, Arg: arg, Type: schema.TypeBool}
		default:
			l.addBlocking(CodeUnsupportedOperator, CategoryUnsupported, n.Op.String(),
				fmt.Sprintf("unsupported unary operator %q", n.Op.String()), "")
			return nil
		}

	case *ast.IsNullExpr:
		arg := l.lowerExpr(n.Expr, sc, allowAgg)
		if arg == nil {
			return nil
		}
		op := ir.UnaryIsNull
		if n.Not {
			op = ir.UnaryIsNotNull
		}
		return &ir.UnaryExpr{Op: op, Arg: arg, Type: schema.TypeBool}

	case *ast.IsTruthExpr:
		arg := l.lowerExpr(n.Expr, sc, allowAgg)
		if arg == nil {
			return nil
		}
		var op ir.UnaryOp
		if n.True != 0 {
			if n.Not {
				op = ir.UnaryIsNotTrue
			} else {
				op = ir.UnaryIsTrue
			}
		} else {
			if n.Not {
				op = ir.UnaryIsNotFalse
			} else {
				op = ir.UnaryIsFalse
			}
		}
		return &ir.UnaryExpr{Op: op, Arg: arg, Type: schema.TypeBool}

	case *ast.BinaryOperationExpr:
		if op := mysqlComparison(n.Op); op != "" {
			left := l.operands(n.L, sc, allowAgg)
			if sub, ok := unwrapMySQL(n.R).(*ast.SubqueryExpr); ok && len(left) > 1 {
				l.profile.HasSubqueries = true
				return compareSubquery(l, &ir.InSubqueryExpr{
					Exprs: left, Subquery: l.lowerSubquery(sub, sc), Op: op, Single: true,
				})
			}
			return compareRows(l, op, left, l.operands(n.R, sc, allowAgg))
		}
		left := l.lowerExpr(n.L, sc, allowAgg)
		right := l.lowerExpr(n.R, sc, allowAgg)
		if left == nil || right == nil {
			return nil
		}
		return l.lowerMySQLBinaryOp(n.Op, left, right)

	case *ast.BetweenExpr:
		val := l.lowerExpr(n.Expr, sc, allowAgg)
		lo := l.lowerExpr(n.Left, sc, allowAgg)
		hi := l.lowerExpr(n.Right, sc, allowAgg)
		if val == nil || lo == nil || hi == nil {
			return nil
		}
		ge := &ir.BinaryExpr{Op: ir.BinGte, Left: val, Right: lo, Type: schema.TypeBool}
		le := &ir.BinaryExpr{Op: ir.BinLte, Left: val, Right: hi, Type: schema.TypeBool}
		and := &ir.BinaryExpr{Op: ir.BinAnd, Left: ge, Right: le, Type: schema.TypeBool}
		if n.Not {
			return &ir.UnaryExpr{Op: ir.UnaryNot, Arg: and, Type: schema.TypeBool}
		}
		return and

	case *ast.PatternInExpr:
		args := l.operands(n.Expr, sc, allowAgg)
		if len(args) == 0 {
			return nil
		}
		if n.Sel != nil {
			l.profile.HasSubqueries = true
			subNode, ok := n.Sel.(*ast.SubqueryExpr)
			if !ok {
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "IN", "unsupported IN subquery", "")
				return nil
			}
			return compareSubquery(l, &ir.InSubqueryExpr{
				Exprs: args, Subquery: l.lowerSubquery(subNode, sc), Op: ir.BinEq, Not: n.Not,
			})
		}
		if len(args) > 1 {
			return rowInList(l, args, n.List, n.Not, sc, allowAgg, l.operands)
		}
		lhs := args[0]
		var list []ir.Expr
		for _, item := range n.List {
			ex := l.lowerExpr(item, sc, allowAgg)
			if ex == nil {
				return nil
			}
			list = append(list, ex)
		}
		// sqlc.slice(...) inside IN (...) -> symbolic array membership!
		if len(list) == 1 {
			if p, ok := list[0].(*ir.ParamRef); ok && p.IsArray {
				elemType := p.Type
				if elemType == schema.TypeUnknown {
					elemType = lhs.ExprType()
				}
				if n.Not {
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
		return &ir.InListExpr{Expr: lhs, List: list, Not: n.Not}

	case *ast.ExistsSubqueryExpr:
		l.profile.HasSubqueries = true
		subNode, ok := n.Sel.(*ast.SubqueryExpr)
		if !ok {
			l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "EXISTS", "unsupported EXISTS subquery", "")
			return nil
		}
		subQ := l.lowerSubquery(subNode, sc)
		if subQ == nil {
			return nil
		}
		return &ir.ExistsExpr{Subquery: subQ, Not: n.Not}

	case *ast.SubqueryExpr:
		l.profile.HasSubqueries = true
		subQ := l.lowerSubquery(n, sc)
		if subQ == nil {
			return nil
		}
		if len(subQ.OutputAttrs()) != 1 {
			l.addBlocking(CodeSubqueryMultiColumn, CategorySchema, "SCALAR_SUBQUERY",
				fmt.Sprintf("scalar subquery must return exactly 1 column, got %d", len(subQ.OutputAttrs())), "")
			return nil
		}
		return &ir.ScalarSubqueryExpr{Subquery: subQ, Type: subQ.OutputAttrs()[0].Type}

	case *ast.CompareSubqueryExpr:
		l.profile.HasSubqueries = true
		sub, ok := unwrapMySQL(n.R).(*ast.SubqueryExpr)
		if !ok {
			l.addBlocking(CodeQuantifiedSubquery, CategoryUnsupported, "ANY/ALL/SOME", "expected a subquery", "")
			return nil
		}
		return compareSubquery(l, &ir.InSubqueryExpr{
			Exprs: l.operands(n.L, sc, allowAgg), Subquery: l.lowerSubquery(sub, sc),
			Op: mysqlComparison(n.Op), All: n.All,
		})

	case *ast.PatternLikeOrIlikeExpr:
		lhs := l.lowerExpr(n.Expr, sc, allowAgg)
		pat := l.lowerExpr(n.Pattern, sc, allowAgg)
		if lhs == nil || pat == nil {
			return nil
		}
		ufName := "like"
		if !n.IsLike {
			ufName = "ilike"
		}
		recordUF(&l.profile, ufName)
		res := ir.Expr(&ir.FuncExpr{
			Name:       ufName,
			Args:       []ir.Expr{lhs, pat},
			Type:       schema.TypeBool,
			StrictNull: true,
		})
		if n.Not {
			return &ir.UnaryExpr{Op: ir.UnaryNot, Arg: res, Type: schema.TypeBool}
		}
		return res

	case *ast.PatternRegexpExpr:
		lhs := l.lowerExpr(n.Expr, sc, allowAgg)
		pat := l.lowerExpr(n.Pattern, sc, allowAgg)
		if lhs == nil || pat == nil {
			return nil
		}
		recordUF(&l.profile, "regexp")
		res := ir.Expr(&ir.FuncExpr{
			Name:       "regexp",
			Args:       []ir.Expr{lhs, pat},
			Type:       schema.TypeBool,
			StrictNull: true,
		})
		if n.Not {
			return &ir.UnaryExpr{Op: ir.UnaryNot, Arg: res, Type: schema.TypeBool}
		}
		return res

	case *ast.CaseExpr:
		var baseVal ir.Expr
		if n.Value != nil {
			baseVal = l.lowerExpr(n.Value, sc, allowAgg)
			if baseVal == nil {
				return nil
			}
		}
		var whens []ir.CaseWhen
		resType := schema.TypeUnknown
		for _, wc := range n.WhenClauses {
			cond := l.lowerExpr(wc.Expr, sc, allowAgg)
			res := l.lowerExpr(wc.Result, sc, allowAgg)
			if cond == nil || res == nil {
				return nil
			}
			if baseVal != nil {
				cond = &ir.BinaryExpr{Op: ir.BinEq, Left: baseVal, Right: cond, Type: schema.TypeBool}
			}
			if resType == schema.TypeUnknown && res.ExprType() != schema.TypeUnknown {
				resType = res.ExprType()
			}
			whens = append(whens, ir.CaseWhen{Cond: cond, Result: res})
		}
		var elseExpr ir.Expr
		if n.ElseClause != nil {
			elseExpr = l.lowerExpr(n.ElseClause, sc, allowAgg)
			if elseExpr == nil {
				return nil
			}
			if resType == schema.TypeUnknown {
				resType = elseExpr.ExprType()
			}
		}
		if resType == schema.TypeUnknown {
			resType = schema.TypeInt
		}
		return &ir.CaseExpr{Whens: whens, Else: elseExpr, Type: resType}

	case *ast.WindowFuncExpr:
		return l.lowerMySQLWindowFunc(n, sc, allowAgg)

	case *ast.AggregateFuncExpr:
		if !allowAgg {
			l.addBlocking(CodeInvalidGroupBy, CategorySchema, n.F,
				fmt.Sprintf("aggregate function %s is not allowed in this clause", strings.ToUpper(n.F)), "")
			return nil
		}
		if l.inAgg {
			l.addBlocking(CodeNestedAggregate, CategorySchema, n.F,
				fmt.Sprintf("nested aggregate function %s(...) inside another aggregate is invalid SQL", strings.ToUpper(n.F)),
				"compute the inner aggregate in a CTE or derived table first")
			return nil
		}
		return l.lowerMySQLAgg(n, sc)

	case *ast.FuncCastExpr:
		arg := l.lowerExpr(n.Expr, sc, allowAgg)
		if arg == nil {
			return nil
		}
		targetType := schema.TypeInt
		var bw, prec, scale int
		if n.Tp != nil {
			raw := n.Tp.CompactStr()
			targetType = schema.NormalizeSQLType(raw)
			bw, prec, scale = schema.ParseNumericSpec(raw)
			if targetType == schema.TypeFloat && n.Tp.GetFlen() > 0 && n.Tp.GetDecimal() >= 0 {
				upper := strings.ToUpper(raw)
				if strings.HasPrefix(upper, "DECIMAL") || strings.HasPrefix(upper, "NUMERIC") || strings.HasPrefix(upper, "DEC") {
					prec = n.Tp.GetFlen()
					scale = n.Tp.GetDecimal()
				}
			}
		}
		if targetType == schema.TypeFloat {
			l.profile.HasFloatOrAvg = true
			if lit, ok := arg.(*ir.Literal); ok && lit.Type == schema.TypeString && !lit.IsNull {
				text := strings.TrimSpace(lit.StrVal)
				if text == "" {
					l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "CAST", "empty numeric literal", "")
					return nil
				}
				arg = &ir.Literal{Type: schema.TypeFloat, Exact: text}
			}
		}
		return &ir.CastExpr{Arg: arg, TargetType: targetType, BitWidth: bw, Precision: prec, Scale: scale}

	case *ast.FuncCallExpr:
		return l.lowerMySQLFunc(n, sc, allowAgg)

	default:
		l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, fmt.Sprintf("%T", e),
			fmt.Sprintf("unsupported MySQL expression node %T", e), "")
		return nil
	}
}

func (l *mysqlLowerer) lowerSubquery(sub *ast.SubqueryExpr, outerScope *Scope) ir.Query {
	switch q := sub.Query.(type) {
	case *ast.SelectStmt:
		return l.lowerSelect(q, outerScope)
	case *ast.SetOprStmt:
		return l.lowerSetOpr(q, outerScope)
	default:
		l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "SUBQUERY",
			fmt.Sprintf("unsupported subquery body %T", q), "")
		return nil
	}
}

func (l *mysqlLowerer) lowerMySQLBinaryOp(op opcode.Op, left, right ir.Expr) ir.Expr {
	switch op {
	case opcode.Plus:
		return &ir.BinaryExpr{Op: ir.BinAdd, Left: left, Right: right, Type: promoteNumType(left.ExprType(), right.ExprType())}
	case opcode.Minus:
		return &ir.BinaryExpr{Op: ir.BinSub, Left: left, Right: right, Type: promoteNumType(left.ExprType(), right.ExprType())}
	case opcode.Mul:
		return &ir.BinaryExpr{Op: ir.BinMul, Left: left, Right: right, Type: promoteNumType(left.ExprType(), right.ExprType())}
	case opcode.Div:
		l.profile.HasFloatOrAvg = true
		return &ir.BinaryExpr{Op: ir.BinDiv, Left: left, Right: right, Type: schema.TypeFloat}
	case opcode.IntDiv:
		return &ir.BinaryExpr{Op: ir.BinIntDiv, Left: left, Right: right, Type: schema.TypeInt}
	case opcode.Mod:
		return &ir.BinaryExpr{Op: ir.BinMod, Left: left, Right: right, Type: schema.TypeInt}
	case opcode.LogicAnd:
		return &ir.BinaryExpr{Op: ir.BinAnd, Left: left, Right: right, Type: schema.TypeBool}
	case opcode.LogicOr:
		return &ir.BinaryExpr{Op: ir.BinOr, Left: left, Right: right, Type: schema.TypeBool}
	case opcode.LogicXor:
		// a XOR b <=> (a AND NOT b) OR (NOT a AND b)
		return &ir.BinaryExpr{
			Op: ir.BinOr,
			Left: &ir.BinaryExpr{
				Op:    ir.BinAnd,
				Left:  left,
				Right: &ir.UnaryExpr{Op: ir.UnaryNot, Arg: right, Type: schema.TypeBool},
				Type:  schema.TypeBool,
			},
			Right: &ir.BinaryExpr{
				Op:    ir.BinAnd,
				Left:  &ir.UnaryExpr{Op: ir.UnaryNot, Arg: left, Type: schema.TypeBool},
				Right: right,
				Type:  schema.TypeBool,
			},
			Type: schema.TypeBool,
		}
	default:
		l.addBlocking(CodeUnsupportedOperator, CategoryUnsupported, op.String(),
			fmt.Sprintf("unsupported MySQL binary operator %q", op.String()), "")
		return nil
	}
}

func (l *mysqlLowerer) lowerMySQLAgg(n *ast.AggregateFuncExpr, sc *Scope) ir.Expr {
	fn := strings.ToUpper(n.F)
	l.inAgg = true
	defer func() { l.inAgg = false }()

	switch fn {
	case "COUNT":
		if len(n.Args) == 0 {
			return &ir.AggExpr{Func: ir.AggCount, Star: true, Type: schema.TypeInt}
		}
		if len(n.Args) == 1 {
			// TiDB represents COUNT(*) as ValueExpr(1) or wildcard depending on form; check OrigText.
			if ve, ok := n.Args[0].(*test_driver.ValueExpr); ok && !n.Distinct && ve.Datum.Kind() == test_driver.KindInt64 {
				// COUNT(1) is semantically identical to COUNT(*).
				return &ir.AggExpr{Func: ir.AggCount, Star: true, Type: schema.TypeInt}
			}
			arg := l.lowerExpr(n.Args[0], sc, false)
			if arg == nil {
				return nil
			}
			return &ir.AggExpr{Func: ir.AggCount, Arg: arg, Distinct: n.Distinct, Type: schema.TypeInt}
		}
		l.addBlocking(CodeUnsupportedAggregate, CategoryUnsupported, "COUNT(multi)",
			"COUNT with multiple arguments is not supported", "")
		return nil

	case "SUM":
		if len(n.Args) != 1 {
			l.addBlocking(CodeUnsupportedAggregate, CategoryUnsupported, "SUM", "SUM requires 1 argument", "")
			return nil
		}
		arg := l.lowerExpr(n.Args[0], sc, false)
		if arg == nil {
			return nil
		}
		tp := schema.TypeInt
		if arg.ExprType() == schema.TypeFloat {
			tp = schema.TypeFloat
			l.profile.HasFloatOrAvg = true
		}
		return &ir.AggExpr{Func: ir.AggSum, Arg: arg, Distinct: n.Distinct, Type: tp}

	case "AVG":
		if len(n.Args) != 1 {
			l.addBlocking(CodeUnsupportedAggregate, CategoryUnsupported, "AVG", "AVG requires 1 argument", "")
			return nil
		}
		l.profile.HasFloatOrAvg = true
		arg := l.lowerExpr(n.Args[0], sc, false)
		if arg == nil {
			return nil
		}
		return &ir.AggExpr{Func: ir.AggAvg, Arg: arg, Distinct: n.Distinct, Type: schema.TypeFloat}

	case "MIN":
		if len(n.Args) != 1 {
			l.addBlocking(CodeUnsupportedAggregate, CategoryUnsupported, "MIN", "MIN requires 1 argument", "")
			return nil
		}
		arg := l.lowerExpr(n.Args[0], sc, false)
		if arg == nil {
			return nil
		}
		return &ir.AggExpr{Func: ir.AggMin, Arg: arg, Type: arg.ExprType()}

	case "MAX":
		if len(n.Args) != 1 {
			l.addBlocking(CodeUnsupportedAggregate, CategoryUnsupported, "MAX", "MAX requires 1 argument", "")
			return nil
		}
		arg := l.lowerExpr(n.Args[0], sc, false)
		if arg == nil {
			return nil
		}
		return &ir.AggExpr{Func: ir.AggMax, Arg: arg, Type: arg.ExprType()}

	default:
		l.addBlocking(CodeUnsupportedAggregate, CategoryUnsupported, fn,
			fmt.Sprintf("aggregate function %s is not supported by VeriEQL", fn),
			"only COUNT, SUM, AVG, MIN, MAX, BOOL_AND, BOOL_OR are modeled in SMT")
		return nil
	}
}

func (l *mysqlLowerer) lowerMySQLFunc(n *ast.FuncCallExpr, sc *Scope, allowAgg bool) ir.Expr {
	fn := strings.ToUpper(n.FnName.O)
	switch fn {
	case "IF":
		if len(n.Args) != 3 {
			l.addBlocking(CodeSyntaxError, CategorySyntax, "IF", "IF() requires 3 arguments", "")
			return nil
		}
		cond := l.lowerExpr(n.Args[0], sc, allowAgg)
		thenE := l.lowerExpr(n.Args[1], sc, allowAgg)
		elseE := l.lowerExpr(n.Args[2], sc, allowAgg)
		if cond == nil || thenE == nil || elseE == nil {
			return nil
		}
		tp := thenE.ExprType()
		if tp == schema.TypeUnknown {
			tp = elseE.ExprType()
		}
		return &ir.CaseExpr{Whens: []ir.CaseWhen{{Cond: cond, Result: thenE}}, Else: elseE, Type: tp}

	case "IFNULL", "COALESCE":
		if len(n.Args) < 2 {
			l.addBlocking(CodeSyntaxError, CategorySyntax, fn, fmt.Sprintf("%s requires at least 2 arguments", fn), "")
			return nil
		}
		var args []ir.Expr
		tp := schema.TypeUnknown
		for _, a := range n.Args {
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
			tp = schema.TypeInt
		}
		return &ir.CoalesceExpr{Args: args, Type: tp}

	case "NULLIF":
		if len(n.Args) != 2 {
			l.addBlocking(CodeSyntaxError, CategorySyntax, "NULLIF", "NULLIF requires 2 arguments", "")
			return nil
		}
		a := l.lowerExpr(n.Args[0], sc, allowAgg)
		b := l.lowerExpr(n.Args[1], sc, allowAgg)
		if a == nil || b == nil {
			return nil
		}
		return &ir.NullIfExpr{Left: a, Right: b, Type: a.ExprType()}

	case "ABS":
		if len(n.Args) != 1 {
			l.addBlocking(CodeSyntaxError, CategorySyntax, "ABS", "ABS requires 1 argument", "")
			return nil
		}
		a := l.lowerExpr(n.Args[0], sc, allowAgg)
		if a == nil {
			return nil
		}
		return &ir.UnaryExpr{Op: ir.UnaryAbs, Arg: a, Type: a.ExprType()}

	case "ROUND":
		if len(n.Args) < 1 || len(n.Args) > 2 {
			l.addBlocking(CodeSyntaxError, CategorySyntax, "ROUND", "ROUND requires 1 or 2 arguments", "")
			return nil
		}
		a := l.lowerExpr(n.Args[0], sc, allowAgg)
		if a == nil {
			return nil
		}
		scale := 0
		if len(n.Args) == 2 {
			v, ok := extractMySQLIntLit(n.Args[1])
			if !ok {
				l.addBlocking(CodeUnsupportedExpr, CategoryUnsupported, "ROUND", "ROUND scale must be an integer constant", "")
				return nil
			}
			scale = int(v)
		}
		l.profile.HasFloatOrAvg = true
		return &ir.RoundExpr{Arg: a, Scale: scale, Type: schema.TypeFloat}

	case "MOD":
		if len(n.Args) != 2 {
			l.addBlocking(CodeSyntaxError, CategorySyntax, "MOD", "MOD requires 2 arguments", "")
			return nil
		}
		a := l.lowerExpr(n.Args[0], sc, allowAgg)
		b := l.lowerExpr(n.Args[1], sc, allowAgg)
		if a == nil || b == nil {
			return nil
		}
		return &ir.BinaryExpr{Op: ir.BinMod, Left: a, Right: b, Type: schema.TypeInt}

	case "DATEDIFF":
		if len(n.Args) != 2 {
			l.addBlocking(CodeSyntaxError, CategorySyntax, "DATEDIFF", "DATEDIFF requires 2 arguments", "")
			return nil
		}
		a := l.lowerExpr(n.Args[0], sc, allowAgg)
		b := l.lowerExpr(n.Args[1], sc, allowAgg)
		if a == nil || b == nil {
			return nil
		}
		return &ir.BinaryExpr{Op: ir.BinSub, Left: a, Right: b, Type: schema.TypeInt}

	default:
		if isVolatileFunc(fn) {
			l.addBlocking(CodeNonDeterministicFunc, CategoryUnsupported, fn,
				fmt.Sprintf("non-deterministic or time-dependent function %s() cannot be formally verified as equivalent", fn),
				"replace volatile time/random functions with explicit parameters or verify via runtime testing")
			return nil
		}
		if spec, ok := lookupDeterministicUF(dialect.MySQL, fn); ok {
			var args []ir.Expr
			for _, a := range n.Args {
				ex := l.lowerExpr(a, sc, allowAgg)
				if ex == nil {
					return nil
				}
				args = append(args, ex)
			}
			retType := spec.ReturnType
			if (fn == "GREATEST" || fn == "LEAST") && len(args) > 0 && args[0].ExprType() != schema.TypeUnknown {
				retType = args[0].ExprType()
			}
			recordUF(&l.profile, spec.CanonicalName)
			return &ir.FuncExpr{
				Name:       spec.CanonicalName,
				Args:       args,
				Type:       retType,
				StrictNull: spec.StrictNull,
			}
		}
		l.addBlocking(CodeUnsupportedFunction, CategoryUnsupported, fn,
			fmt.Sprintf("scalar function %s(...) is not modeled by VeriEQL SMT encoding", fn),
			"VeriEQL supports arithmetic, CASE/IF, COALESCE/IFNULL, NULLIF, ABS, MOD, CAST, DATEDIFF, and standard deterministic scalar functions via uninterpreted functions")
		return nil
	}
}

func (l *mysqlLowerer) checkStringEq(left, right ir.Expr) {
	if left.ExprType() == schema.TypeString || right.ExprType() == schema.TypeString {
		l.profile.HasStringEquality = true
		if c, ok := left.(*ir.ColRef); ok && c.Type == schema.TypeString && c.Collation == "" {
			l.profile.HasImplicitCollate = true
		}
		if c, ok := right.(*ir.ColRef); ok && c.Type == schema.TypeString && c.Collation == "" {
			l.profile.HasImplicitCollate = true
		}
	}
}

func (l *mysqlLowerer) inspectCountThreshold(e ir.Expr) {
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

func (l *mysqlLowerer) hasBlocking() bool {
	for _, iss := range l.issues {
		if iss.Severity == SeverityBlocking {
			return true
		}
	}
	return false
}

func isCountAgg(e ir.Expr) bool {
	a, ok := e.(*ir.AggExpr)
	return ok && a.Func == ir.AggCount
}

func lowerMySQLValue(v *test_driver.ValueExpr) ir.Expr {
	switch v.Datum.Kind() {
	case test_driver.KindNull:
		return &ir.Literal{IsNull: true, Type: schema.TypeUnknown}
	case test_driver.KindInt64:
		return &ir.Literal{Type: schema.TypeInt, IntVal: v.Datum.GetInt64()}
	case test_driver.KindUint64:
		return &ir.Literal{Type: schema.TypeInt, Exact: strconv.FormatUint(v.Datum.GetUint64(), 10)}
	case test_driver.KindFloat32, test_driver.KindFloat64:
		return &ir.Literal{Type: schema.TypeFloat, FloatVal: v.Datum.GetFloat64()}
	case test_driver.KindMysqlDecimal:
		return &ir.Literal{Type: schema.TypeFloat, Exact: v.Datum.GetMysqlDecimal().String()}
	case test_driver.KindString:
		s := v.Datum.GetString()
		if isISOTimestamp(s) {
			return &ir.Literal{Type: schema.TypeTimestamp, StrVal: s}
		}
		if isISODate(s) {
			return &ir.Literal{Type: schema.TypeDate, StrVal: s}
		}
		return &ir.Literal{Type: schema.TypeString, StrVal: s}
	default:
		return &ir.Literal{Type: schema.TypeString, StrVal: fmt.Sprint(v.Datum.GetValue())}
	}
}

func extractMySQLIntLit(e ast.ExprNode) (int64, bool) {
	if ve, ok := e.(*test_driver.ValueExpr); ok {
		switch ve.Datum.Kind() {
		case test_driver.KindInt64:
			return ve.Datum.GetInt64(), true
		case test_driver.KindUint64:
			return int64(ve.Datum.GetUint64()), true
		}
	}
	return 0, false
}

func extractMySQLColNames(cols []*ast.ColumnName) []string {
	out := make([]string, 0, len(cols))
	for _, c := range cols {
		out = append(out, strings.ToLower(c.Name.O))
	}
	return out
}

func renameSubquery(sub ir.Query, alias string) ir.Query {
	attrs := make([]ir.Attr, len(sub.OutputAttrs()))
	copy(attrs, sub.OutputAttrs())
	if alias != "" {
		for i := range attrs {
			attrs[i].Table = alias
		}
	}
	return &ir.Rename{Input: sub, Alias: alias, Attrs: attrs}
}

func buildNaturalJoinPred(leftAttrs, rightAttrs []ir.Attr) ir.Expr {
	var preds []ir.Expr
	for i, la := range leftAttrs {
		for j, ra := range rightAttrs {
			if la.Name != "" && la.Name == ra.Name {
				preds = append(preds, &ir.BinaryExpr{
					Op:    ir.BinEq,
					Left:  &ir.ColRef{Index: i, Table: la.Table, Name: la.Name, Type: la.Type},
					Right: &ir.ColRef{Index: len(leftAttrs) + j, Table: ra.Table, Name: ra.Name, Type: ra.Type},
					Type:  schema.TypeBool,
				})
			}
		}
	}
	return conjoin(preds)
}

func buildUsingPred(leftAttrs, rightAttrs []ir.Attr, cols []string) (ir.Expr, string) {
	var preds []ir.Expr
	for _, c := range cols {
		li, ri := -1, -1
		for i, a := range leftAttrs {
			if a.Name == c {
				li = i
				break
			}
		}
		for j, a := range rightAttrs {
			if a.Name == c {
				ri = j
				break
			}
		}
		if li == -1 || ri == -1 {
			return nil, fmt.Sprintf("USING column %q not found on both sides of join", c)
		}
		la, ra := leftAttrs[li], rightAttrs[ri]
		preds = append(preds, &ir.BinaryExpr{
			Op:    ir.BinEq,
			Left:  &ir.ColRef{Index: li, Table: la.Table, Name: la.Name, Type: la.Type},
			Right: &ir.ColRef{Index: len(leftAttrs) + ri, Table: ra.Table, Name: ra.Name, Type: ra.Type},
			Type:  schema.TypeBool,
		})
	}
	return conjoin(preds), ""
}

func conjoin(preds []ir.Expr) ir.Expr {
	if len(preds) == 0 {
		return &ir.Literal{Type: schema.TypeBool, BoolVal: true}
	}
	cur := preds[0]
	for _, p := range preds[1:] {
		cur = &ir.BinaryExpr{Op: ir.BinAnd, Left: cur, Right: p, Type: schema.TypeBool}
	}
	return cur
}

func promoteNumType(a, b schema.DataType) schema.DataType {
	if a == schema.TypeFloat || b == schema.TypeFloat {
		return schema.TypeFloat
	}
	return schema.TypeInt
}

func (l *mysqlLowerer) lowerMySQLWindowFunc(n *ast.WindowFuncExpr, sc *Scope, allowAgg bool) ir.Expr {
	fn := strings.ToUpper(n.Name)
	if !allowAgg || sc.inWindow || l.inAgg {
		l.addBlocking(CodeWindowFunction, CategorySchema, fn,
			fmt.Sprintf("window function %s(...) OVER (...) is only allowed in SELECT and ORDER BY", fn),
			"compute window functions in a CTE or derived table before filtering in WHERE")
		return nil
	}
	if n.IgnoreNull || n.FromLast || n.Distinct {
		l.addBlocking(CodeWindowFunction, CategoryUnsupported, fn, "IGNORE NULLS, FROM LAST and DISTINCT window arguments are not supported", "")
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

	switch fn {
	case "LAG", "LEAD", "FIRST_VALUE", "LAST_VALUE":
		w, err := navigationArgs(fn, len(n.Args), func(i int) ir.Expr { return l.lowerExpr(n.Args[i], sc, true) },
			func() (int64, bool) { return extractMySQLIntLit(n.Args[1]) }, &l.profile)
		if err != nil {
			l.addBlocking(CodeWindowFunction, CategoryUnsupported, fn, err.Error(), "")
			return nil
		}
		if w == nil {
			return nil
		}
		wf, arg, resType, offset, fallback = w.Func, w.Arg, w.Type, w.Offset, w.Default
		l.issues = append(l.issues, windowTiesIssue(l.queryID, fn))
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
		if len(n.Args) == 0 {
			star = true
		} else if len(n.Args) == 1 {
			if lit, ok := n.Args[0].(*test_driver.ValueExpr); ok && lit.Datum.GetInt64() == 1 && !n.Distinct {
				// COUNT(*) is parsed as COUNT(1) in TiDB parser.
				arg = lowerMySQLValue(lit)
			} else {
				arg = l.lowerExpr(n.Args[0], sc, true)
				if arg == nil {
					return nil
				}
			}
		} else {
			l.addBlocking(CodeWindowFunction, CategorySchema, "COUNT", "COUNT OVER requires 0 or 1 argument", "")
			return nil
		}
	case "SUM", "AVG", "MIN", "MAX":
		if len(n.Args) != 1 {
			l.addBlocking(CodeWindowFunction, CategorySchema, fn, fmt.Sprintf("%s OVER requires 1 argument", fn), "")
			return nil
		}
		arg = l.lowerExpr(n.Args[0], sc, true)
		if arg == nil {
			return nil
		}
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

	spec := l.resolveWindow(&n.Spec)
	if spec == nil {
		return nil
	}
	partClause := spec.PartitionBy
	ordClause := spec.OrderBy
	frameClause := spec.Frame

	var partBy []ir.Expr
	if partClause != nil {
		for _, item := range partClause.Items {
			pe := l.lowerExpr(item.Expr, sc, true)
			if pe == nil {
				return nil
			}
			partBy = append(partBy, pe)
		}
	}

	var orderBy []ir.OrderKey
	if ordClause != nil {
		for _, item := range ordClause.Items {
			oe := l.lowerExpr(item.Expr, sc, true)
			if oe == nil {
				return nil
			}
			orderBy = append(orderBy, ir.OrderKey{
				Expr:       oe,
				Desc:       item.Desc,
				NullsFirst: dialect.MySQL.DefaultNullsFirst(item.Desc),
			})
		}
	}

	var frame *ir.WindowFrame
	if frameClause != nil {
		if frameClause.Type == ast.Groups {
			l.addBlocking(CodeWindowFunction, CategoryUnsupported, "GROUPS FRAME",
				"GROUPS window frame mode is not supported; use ROWS or RANGE", "")
			return nil
		}
		mode := ir.FrameRange
		if frameClause.Type == ast.Rows {
			mode = ir.FrameRows
		}
		convBound := func(fb ast.FrameBound) (ir.WindowBound, bool) {
			switch fb.Type {
			case ast.CurrentRow:
				return ir.WindowBound{Kind: ir.BoundCurrentRow}, true
			case ast.Preceding:
				if fb.UnBounded {
					return ir.WindowBound{Kind: ir.BoundUnboundedPreceding}, true
				}
				v, ok := extractMySQLIntLit(fb.Expr)
				if !ok || v < 0 || mode == ir.FrameRange {
					l.addBlocking(CodeWindowFunction, CategoryUnsupported, "WINDOW FRAME",
						"window frame offset must be a non-negative integer constant in ROWS mode", "")
					return ir.WindowBound{}, false
				}
				if v+1 > l.profile.MaxWindowThreshold {
					l.profile.MaxWindowThreshold = v + 1
				}
				return ir.WindowBound{Kind: ir.BoundPreceding, Offset: v}, true
			case ast.Following:
				if fb.UnBounded {
					return ir.WindowBound{Kind: ir.BoundUnboundedFollowing}, true
				}
				v, ok := extractMySQLIntLit(fb.Expr)
				if !ok || v < 0 || mode == ir.FrameRange {
					l.addBlocking(CodeWindowFunction, CategoryUnsupported, "WINDOW FRAME",
						"window frame offset must be a non-negative integer constant in ROWS mode", "")
					return ir.WindowBound{}, false
				}
				if v+1 > l.profile.MaxWindowThreshold {
					l.profile.MaxWindowThreshold = v + 1
				}
				return ir.WindowBound{Kind: ir.BoundFollowing, Offset: v}, true
			}
			return ir.WindowBound{Kind: ir.BoundCurrentRow}, true
		}
		sb, ok := convBound(frameClause.Extent.Start)
		if !ok {
			return nil
		}
		eb, ok := convBound(frameClause.Extent.End)
		if !ok {
			return nil
		}
		if sb.Kind == ir.BoundUnboundedFollowing || eb.Kind == ir.BoundUnboundedPreceding ||
			sb.Kind == ir.BoundCurrentRow && eb.Kind == ir.BoundPreceding ||
			sb.Kind == ir.BoundFollowing && (eb.Kind == ir.BoundCurrentRow || eb.Kind == ir.BoundPreceding) {
			l.addBlocking(CodeWindowFunction, CategorySchema, "WINDOW FRAME", "invalid window frame boundaries", "")
			return nil
		}
		frame = &ir.WindowFrame{Mode: mode, Start: sb, End: eb}
	}

	return &ir.WindowExpr{
		Func:        wf,
		Arg:         arg,
		Offset:      offset,
		Default:     fallback,
		Star:        star,
		Distinct:    n.Distinct,
		PartitionBy: partBy,
		OrderBy:     orderBy,
		Frame:       frame,
		Type:        resType,
	}
}

func isISODate(s string) bool {
	if len(s) != 10 {
		return false
	}
	if s[4] != '-' || s[7] != '-' {
		return false
	}
	for i, ch := range s {
		if i == 4 || i == 7 {
			continue
		}
		if ch < '0' || ch > '9' {
			return false
		}
	}
	return true
}
