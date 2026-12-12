package checker

import (
	"context"
	"fmt"
	"strings"

	pg "github.com/pganalyze/pg_query_go/v18"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
)

const (
	MaxRecursionBound = 16
	maxUnrolledRows   = 128 // bag comparison is quadratic; recursive joins can grow exponentially
	levelPrefix       = "_eql_recursive_level_"
)

// CheckRecursive checks the seed plus depth applications of the recursive
// term, not convergence. The request passed by Check has recursion disabled
// so that the translated SELECT pair can use the ordinary verification path.
func CheckRecursive(ctx context.Context, req Request, depth int) (result Result) {
	req.RecursionBound = 0
	defer func() { result.assess("recursive") }()
	if req.Dialect == "" {
		req.Dialect = dialect.Postgres
	}
	if req.MaxBound <= 0 {
		req.MaxBound = DefaultMaxBound
	}
	fail := func(query, msg string) Result {
		return translationFailure(req.Dialect, req.MaxBound, query, frontend.CodeRecursiveCTE, frontend.CategoryUnsupported, msg)
	}
	if depth < 1 || depth > MaxRecursionBound {
		return fail("pair", fmt.Sprintf("recursion_bound must be in 1..%d", MaxRecursionBound))
	}
	if !req.Dialect.Valid() {
		return fail("pair", "bounded recursion supports PostgreSQL and MySQL only")
	}
	rows := req.MaxBound
	if req.AutoBound {
		cap := req.AutoBoundCap
		if cap <= 0 {
			cap = DefaultAutoBoundCap
		}
		rows = max(rows, cap)
	}
	changed := false
	for i, query := range []*string{&req.Q1, &req.Q2} {
		id := fmt.Sprintf("q%d", i+1)
		if req.Dialect == dialect.MySQL {
			stmt, err := parseMySQLStatement(*query)
			if err != nil {
				return translationFailure(req.Dialect, req.MaxBound, id, frontend.CodeSyntaxError, frontend.CategorySyntax, err.Error())
			}
			sql, err := unrollMySQL(stmt, req, depth, rows)
			if err != nil {
				return fail(id, err.Error())
			}
			if sql != "" {
				*query, changed = sql, true
			}
			continue
		}
		stmt, err := parseStatement(*query)
		if err != nil {
			return translationFailure(req.Dialect, req.MaxBound, id, frontend.CodeSyntaxError, frontend.CategorySyntax, err.Error())
		}
		sel := stmt.GetSelectStmt()
		if !sel.GetWithClause().GetRecursive() {
			continue
		}
		*query, err = unrollRecursive(sel, depth, rows)
		if err != nil {
			return fail(id, err.Error())
		}
		changed = true
	}
	if !changed {
		return Check(ctx, req)
	}
	if req.LiveValidator != nil || req.ValidateDSN != "" {
		return fail("pair", "live validation cannot confirm a truncated recursive result")
	}
	r := Check(ctx, req)
	msg := fmt.Sprintf("Recursive CTEs evaluated only through recursion_bound=%d (seed plus %d recursive steps); neither convergence nor the full fixed point was checked.", depth, depth)
	r.Caveats = append(r.Caveats, frontend.Issue{
		Code: "BOUNDED_RECURSION", Severity: frontend.SeverityCaveat, Category: frontend.CategoryLimitation,
		Query: "pair", Feature: "WITH RECURSIVE", Message: msg,
	})
	if r.Verdict == VerdictEquivalent {
		r.Verdict = VerdictEquivalentBounded
		r.Summary = "The unrolled queries are structurally identical."
	}
	r.Summary = msg + " " + r.Summary
	r.Method = "bounded_recursive"
	return r
}

// Each level consumes just the preceding working table. Feeding the accumulated
// UNION ALL back into the step would repeat earlier paths with wrong multiplicity.
func unrollRecursive(outer *pg.SelectStmt, depth, bound int) (string, error) {
	with := outer.WithClause
	outer.WithClause = nil
	if len(with.Ctes) != 1 {
		return "", fmt.Errorf("expected exactly one recursive CTE")
	}
	cte := with.Ctes[0].GetCommonTableExpr()
	body := cte.GetCtequery().GetSelectStmt()
	if body == nil || body.Op != pg.SetOperation_SETOP_UNION || !body.All ||
		body.WithClause != nil || len(body.SortClause) != 0 || body.LimitCount != nil ||
		body.LimitOffset != nil || len(body.LockingClause) != 0 || cte.SearchClause != nil || cte.CycleClause != nil {
		return "", fmt.Errorf("expected seed UNION ALL step without nesting, ordering, limits or SEARCH/CYCLE")
	}
	seed, step := body.Larg, body.Rarg
	if !recursiveTerm(seed) || !recursiveTerm(step) || !recursiveTerm(outer) {
		return "", fmt.Errorf("recursive terms and output must be simple row-local SELECTs (or a VALUES seed)")
	}
	if len(outer.FromClause) != 1 || !simpleRelation(outer.FromClause[0].GetRangeVar()) ||
		outer.FromClause[0].GetRangeVar().Relname != cte.Ctename || strings.HasPrefix(cte.Ctename, levelPrefix) {
		return "", fmt.Errorf("expected a single unqualified recursive CTE as output source")
	}
	cols, err := recursiveColumns(cte, seed)
	if err != nil {
		return "", err
	}
	// One optional base table in the seed and at most one inner join in
	// the step keep the worst-case symbolic row count predictable.
	width := max(1, len(seed.ValuesLists))
	if len(seed.FromClause) > 0 {
		base := seed.FromClause[0].GetRangeVar()
		if len(seed.FromClause) != 1 || !simpleRelation(base) || base.Relname == cte.Ctename || strings.HasPrefix(base.Relname, levelPrefix) {
			return "", fmt.Errorf("seed may read only one non-recursive base table")
		}
		width = bound
	}
	if len(step.FromClause) != 1 {
		return "", fmt.Errorf("expected one recursive reference in the step FROM clause")
	}
	source := step.FromClause[0]
	ref, factor := source.GetRangeVar(), 1
	if join := source.GetJoinExpr(); join != nil {
		ref = join.Larg.GetRangeVar()
		base := join.Rarg.GetRangeVar()
		if base.GetRelname() == cte.Ctename {
			ref, base = base, ref
		}
		if join.Jointype != pg.JoinType_JOIN_INNER || join.Alias != nil || join.Quals == nil ||
			!rowExpr(join.Quals) || !simpleRelation(base) || base.Relname == cte.Ctename || strings.HasPrefix(base.Relname, levelPrefix) {
			return "", fmt.Errorf("recursive step supports only one INNER JOIN ... ON to a base table")
		}
		factor = bound
	}
	if !simpleRelation(ref) || ref.Relname != cte.Ctename {
		return "", fmt.Errorf("step must read the recursive CTE exactly once")
	}
	if ref.Alias == nil {
		ref.Alias = &pg.Alias{Aliasname: ref.Relname}
	}
	main, err := selectSQL(outer)
	if err != nil {
		return "", err
	}
	return recursiveLevels(depth, width, factor, quotePGName(cte.Ctename), cols, main, func(previous string) (string, error) {
		if previous == "" {
			return selectSQL(seed)
		}
		ref.Relname = previous
		return selectSQL(step)
	})
}

// render receives the preceding working table name, or "" for the seed.
func recursiveLevels(depth, width, factor int, name, cols, main string, render func(string) (string, error)) (string, error) {
	remaining := maxUnrolledRows - width
	var defs, union []string
	var previous string
	for i := 0; i <= depth; i++ {
		if i > 0 {
			if remaining <= 0 || width > remaining/factor {
				return "", fmt.Errorf("unrolling exceeds %d symbolic rows; reduce recursion_bound or max_bound", maxUnrolledRows)
			}
			width *= factor
			remaining -= width
		}
		sql, err := render(previous)
		if err != nil {
			return "", err
		}
		level := fmt.Sprintf("%s%d", levelPrefix, i)
		defs = append(defs, level+cols+" AS ("+sql+")")
		union = append(union, "SELECT * FROM "+level)
		previous = level
	}
	defs = append(defs, name+" AS ("+strings.Join(union, " UNION ALL ")+")")
	return "WITH " + strings.Join(defs, ", ") + " " + main, nil
}

func recursiveTerm(s *pg.SelectStmt) bool {
	if !simpleSelect(s) || !rowExpr(s.WhereClause) {
		return false
	}
	for _, t := range s.TargetList {
		v := t.GetResTarget().GetVal()
		fields := v.GetColumnRef().GetFields()
		if !rowExpr(v) && !(len(fields) > 0 && fields[len(fields)-1].GetAStar() != nil) {
			return false
		}
	}
	for _, row := range s.ValuesLists {
		if !rowExprs(row.GetList().GetItems()) {
			return false
		}
	}
	return true
}

func quotePGName(name string) string {
	return `"` + strings.ReplaceAll(name, `"`, `""`) + `"`
}

// Step targets often have no names. Reapply the seed's output names at every
// iteration so references still bind by position in subsequent steps.
func recursiveColumns(cte *pg.CommonTableExpr, seed *pg.SelectStmt) (string, error) {
	var names []string
	for _, n := range cte.Aliascolnames {
		names = append(names, quotePGName(n.GetString_().GetSval()))
	}
	if len(names) == 0 {
		for _, t := range seed.TargetList {
			target := t.GetResTarget()
			name := target.Name
			if fields := target.Val.GetColumnRef().GetFields(); name == "" && len(fields) > 0 {
				name = fields[len(fields)-1].GetString_().GetSval()
			}
			if name == "" {
				return "", fmt.Errorf("provide an explicit recursive CTE column list or named seed projections")
			}
			names = append(names, quotePGName(name))
		}
	}
	if len(names) == 0 {
		return "", fmt.Errorf("VALUES seed requires a CTE column list")
	}
	return "(" + strings.Join(names, ", ") + ")", nil
}
