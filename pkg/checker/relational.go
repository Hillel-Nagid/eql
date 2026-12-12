package checker

import (
	"fmt"
	"strings"

	pg "github.com/pganalyze/pg_query_go/v18"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
)

// Both translations operate on a single parsed statement. Never splice fragments
// captured by textual matches (comments, string literals and aliases matter).
func parseStatement(sql string) (*pg.Node, error) {
	if strings.ContainsRune(sql, 0) {
		return nil, fmt.Errorf("NUL byte in SQL")
	}
	tree, err := pg.Parse(sql, pg.ParseDefault)
	if err != nil {
		return nil, err
	}
	if len(tree.Stmts) != 1 {
		return nil, fmt.Errorf("expected one statement, got %d", len(tree.Stmts))
	}
	return tree.Stmts[0].Stmt, nil
}

func selectSQL(sel *pg.SelectStmt) (string, error) {
	stmt := &pg.Node{Node: &pg.Node_SelectStmt{SelectStmt: sel}}
	return pg.Deparse(&pg.ParseResult{Stmts: []*pg.RawStmt{{Stmt: stmt}}})
}

func translationFailure(d dialect.Dialect, bound int, query string, code frontend.DiagnosticCode, category frontend.Category, msg string) Result {
	r := Result{
		Dialect: d, RequestedBound: bound, Method: "static", Summary: msg,
		Verdict: VerdictInvalidQuery, NextAction: ActionFixQueryOrSchema,
		BlockingIssues: []frontend.Issue{{
			Code: code, Severity: frontend.SeverityBlocking, Category: category, Query: query, Message: msg,
		}},
	}
	if category == frontend.CategoryUnsupported {
		r.Verdict, r.NextAction = VerdictUnsupported, ActionFallbackDBTest
	}
	return r
}

func simpleRelation(r *pg.RangeVar) bool {
	return r != nil && r.Inh && r.Schemaname == "" && r.Catalogname == "" &&
		len(r.Alias.GetColnames()) == 0 && r.Relname == strings.ToLower(r.Relname)
}

func simpleSelect(s *pg.SelectStmt) bool {
	return s != nil && s.Op == pg.SetOperation_SETOP_NONE && s.WithClause == nil &&
		s.IntoClause == nil && len(s.LockingClause) == 0 && len(s.DistinctClause) == 0 &&
		len(s.GroupClause) == 0 && s.HavingClause == nil && len(s.WindowClause) == 0 &&
		len(s.SortClause) == 0 && s.LimitCount == nil && s.LimitOffset == nil
}

// Only row-local expressions can be duplicated safely. This positive list also
// rules out hidden self-references through subqueries, aggregates, SRFs,
// volatile functions, DEFAULT and assignment indirection.
func rowExpr(n *pg.Node) bool {
	switch {
	case n == nil:
		return true // absent optional expression (e.g. WHERE)
	case n.GetAConst() != nil:
		c := n.GetAConst()
		return c.Isnull || c.GetIval() != nil || c.GetBoolval() != nil || c.GetSval() != nil
	case n.GetColumnRef() != nil:
		fields := n.GetColumnRef().Fields
		for _, field := range fields {
			if s := field.GetString_().GetSval(); s == "" || s != strings.ToLower(s) {
				return false
			}
		}
		return len(fields) == 1 || len(fields) == 2
	case n.GetAExpr() != nil:
		e := n.GetAExpr()
		if e.Kind != pg.A_Expr_Kind_AEXPR_OP || len(e.Name) != 1 {
			return false
		}
		switch e.Name[0].GetString_().GetSval() {
		case "+", "-", "*", "=", "<>", "<", "<=", ">", ">=":
			return rowExpr(e.Lexpr) && rowExpr(e.Rexpr)
		}
	case n.GetBoolExpr() != nil:
		return rowExprs(n.GetBoolExpr().Args)
	case n.GetNullTest() != nil:
		return rowExpr(n.GetNullTest().Arg)
	case n.GetBooleanTest() != nil:
		return rowExpr(n.GetBooleanTest().Arg)
	case n.GetCoalesceExpr() != nil:
		return rowExprs(n.GetCoalesceExpr().Args)
	case n.GetCaseExpr() != nil:
		c := n.GetCaseExpr()
		for _, a := range c.Args {
			w := a.GetCaseWhen()
			if w == nil || !rowExpr(w.Expr) || !rowExpr(w.Result) {
				return false
			}
		}
		return rowExpr(c.Arg) && rowExpr(c.Defresult)
	}
	return false
}

func rowExprs(nodes []*pg.Node) bool {
	for _, n := range nodes {
		if !rowExpr(n) {
			return false
		}
	}
	return true
}
