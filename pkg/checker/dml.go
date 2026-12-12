package checker

import (
	"context"
	"fmt"
	"slices"
	"strings"
	"time"

	pg "github.com/pganalyze/pg_query_go/v18"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
	"eql/pkg/schema"
	"eql/pkg/validator"
)

// DMLRequest compares the final target-table bags of two single statements
// against the same initial database. Live validation is explicitly forbidden.
type DMLRequest struct {
	Dialect       dialect.Dialect     `json:"dialect"`
	Schema        *schema.Schema      `json:"schema,omitempty"`
	DDL           string              `json:"ddl,omitempty"`
	Q1            string              `json:"q1"`
	Q2            string              `json:"q2"`
	MaxBound      int                 `json:"max_bound,omitempty"`
	TimeoutPerN   time.Duration       `json:"timeout_per_n,omitempty"`
	StrictNumeric bool                `json:"strict_numeric,omitempty"`
	CheckOverflow bool                `json:"check_overflow,omitempty"`
	StaticOnly    bool                `json:"static_only,omitempty"`
	Z3Binary      string              `json:"z3_binary,omitempty"`
	ValidateDSN   string              `json:"validate_dsn,omitempty"`
	LiveValidator validator.Validator `json:"-"`
}

// CheckDML never executes SQL. Only generated SELECTs and the pre-state
// constraints are passed to the relational checker.
func CheckDML(ctx context.Context, req DMLRequest) (res Result) {
	defer func() { res.assess("dml_state") }()
	start := time.Now()
	defer func() { res.TotalElapsedMS = time.Since(start).Milliseconds() }()
	if req.Dialect == "" {
		req.Dialect = dialect.Postgres
	}
	if req.MaxBound <= 0 {
		req.MaxBound = DefaultMaxBound
	}
	unsupported := func(id, msg string) Result {
		return translationFailure(req.Dialect, req.MaxBound, id, "UNSUPPORTED_DML", frontend.CategoryUnsupported, msg)
	}
	if !req.Dialect.Valid() {
		return unsupported("pair", "DML state verification supports PostgreSQL and MySQL only")
	}
	if req.ValidateDSN != "" || req.LiveValidator != nil {
		return unsupported("pair", "live validation is not supported for DML state verification")
	}
	s := req.Schema
	if s == nil {
		var warnings []string
		var err error
		s, warnings, err = schema.ParseDDL(req.Dialect, req.DDL)
		if err != nil {
			return translationFailure(req.Dialect, req.MaxBound, "schema", frontend.CodeSyntaxError, frontend.CategorySchema, err.Error())
		}
		if len(warnings) != 0 {
			return unsupported("schema", warnings[0])
		}
		if err := checkDMLDDL(req.Dialect, req.DDL); err != nil {
			return unsupported("schema", err.Error())
		}
	} else {
		s = &schema.Schema{Dialect: s.Dialect, Namespace: s.Namespace, Tables: slices.Clone(s.Tables), Constraints: slices.Clone(s.Constraints)}
		for i := range s.Tables {
			s.Tables[i].Columns = slices.Clone(s.Tables[i].Columns)
		}
		if err := s.Normalize(); err != nil {
			return translationFailure(req.Dialect, req.MaxBound, "schema", frontend.CodeMissingSchema, frontend.CategorySchema, err.Error())
		}
	}
	if len(s.Tables) == 0 {
		return translationFailure(req.Dialect, req.MaxBound, "schema", frontend.CodeMissingSchema, frontend.CategorySchema, "a target table schema is required")
	}
	var target string
	var queries [2]string
	for i, sql := range []string{req.Q1, req.Q2} {
		id := fmt.Sprintf("q%d", i+1)
		name, render, err := parseDML(req.Dialect, sql)
		if err != nil {
			return translationFailure(req.Dialect, req.MaxBound, id, frontend.CodeSyntaxError, frontend.CategorySyntax, err.Error())
		}
		if render == nil {
			return unsupported(id, "expected an unqualified single-table UPDATE, DELETE or INSERT")
		}
		if i > 0 && target != name {
			return unsupported("pair", "both statements must modify the same table")
		}
		target = name
		t, ok := s.TableByName(target)
		if !ok {
			return translationFailure(req.Dialect, req.MaxBound, id, frontend.CodeUnknownTable, frontend.CategorySchema, "unknown target table "+target)
		}
		for _, c := range s.Constraints {
			if c.Kind == schema.ConstraintForeignKey && (strings.EqualFold(c.Table, t.Name) || strings.EqualFold(c.RefTable, t.Name)) {
				return unsupported(id, "foreign keys on the target table are unsupported")
			}
		}
		queries[i], err = render(t, s)
		if err != nil {
			return unsupported(id, err.Error())
		}
	}
	res = Check(ctx, Request{
		Dialect: req.Dialect, Schema: s, Q1: queries[0], Q2: queries[1],
		MaxBound: req.MaxBound, TimeoutPerN: req.TimeoutPerN, Z3Binary: req.Z3Binary,
		StaticOnly: req.StaticOnly, StrictNumeric: req.StrictNumeric, CheckOverflow: req.CheckOverflow,
	})
	res.Method = "dml_state"
	res.Summary = fmt.Sprintf("Post-state of %q only. %s", target, res.Summary)
	res.Caveats = append(res.Caveats, frontend.Issue{
		Code: "DML_STATE_ONLY", Severity: frontend.SeverityCaveat, Category: frontend.CategoryLimitation, Query: "pair",
		Message: "Compares the final target-table bag assuming successful execution. Does not model affected-row counts, execution errors, triggers, rules, row security or concurrent writes.",
	})
	return res
}

// The general schema reader intentionally discards some DDL. In particular a
// stored generated column could change even though it isn't a SET target.
func checkDMLDDL(d dialect.Dialect, ddl string) error {
	if d == dialect.MySQL {
		return checkMySQLStateDDL(ddl)
	}
	tree, err := pg.Parse(ddl, pg.ParseDefault)
	if err != nil {
		return err
	}
	for _, stmt := range tree.Stmts {
		create := stmt.Stmt.GetCreateStmt()
		if create == nil || create.Relation.Schemaname != "" || len(create.InhRelations) > 0 ||
			create.Partspec != nil || create.OfTypename != nil {
			return fmt.Errorf("DML requires plain CREATE TABLE definitions without inheritance or partitioning")
		}
		for _, elt := range create.TableElts {
			constraints := []*pg.Node{elt}
			if col := elt.GetColumnDef(); col != nil {
				if len(col.TypeName.GetArrayBounds()) != 0 {
					return fmt.Errorf("array columns are unsupported for DML")
				}
				constraints = col.Constraints
			} else if elt.GetConstraint() == nil {
				return fmt.Errorf("unsupported CREATE TABLE element")
			}
			for _, n := range constraints {
				switch n.GetConstraint().GetContype() {
				case pg.ConstrType_CONSTR_GENERATED, pg.ConstrType_CONSTR_FOREIGN, pg.ConstrType_CONSTR_EXCLUSION:
					return fmt.Errorf("generated columns, foreign keys and exclusion constraints are unsupported for DML")
				}
			}
		}
	}
	return nil
}

type stateRenderer func(*schema.Table, *schema.Schema) (string, error)

func parseDML(d dialect.Dialect, sql string) (string, stateRenderer, error) {
	if d == dialect.MySQL {
		return parseMySQLDML(sql)
	}
	stmt, err := parseStatement(sql)
	if err != nil {
		return "", nil, err
	}
	relation := stmt.GetInsertStmt().GetRelation()
	if u := stmt.GetUpdateStmt(); u != nil {
		relation = u.Relation
	}
	if d := stmt.GetDeleteStmt(); d != nil {
		relation = d.Relation
	}
	if !simpleRelation(relation) {
		return "", nil, nil
	}
	return relation.Relname, func(t *schema.Table, s *schema.Schema) (string, error) {
		return postStateSQL(stmt, relation, t, s)
	}, nil
}

func postStateSQL(stmt *pg.Node, relation *pg.RangeVar, t *schema.Table, s *schema.Schema) (string, error) {
	if len(t.Columns) == 0 {
		return "", fmt.Errorf("target table must have columns")
	}
	base := &pg.SelectStmt{
		Op:         pg.SetOperation_SETOP_NONE,
		FromClause: []*pg.Node{{Node: &pg.Node_RangeVar{RangeVar: relation}}},
	}
	for _, c := range t.Columns {
		col := pg.MakeColumnRefNode([]*pg.Node{pg.MakeStrNode(c.Name)}, -1)
		base.TargetList = append(base.TargetList, pg.MakeResTargetNodeWithNameAndVal(c.Name, col, -1))
	}
	switch {
	case stmt.GetUpdateStmt() != nil:
		u := stmt.GetUpdateStmt()
		if u.WithClause != nil || len(u.FromClause) != 0 || u.ReturningClause != nil || !rowExpr(u.WhereClause) {
			return "", fmt.Errorf("expected row-local UPDATE without WITH, FROM or RETURNING")
		}
		seen := make(map[int]bool)
		for _, n := range u.TargetList {
			a := n.GetResTarget()
			c, pos, ok := t.ColumnByName(a.Name)
			if !ok || seen[pos] || c.Name != a.Name || len(a.Indirection) != 0 || !canAssign(t, *c, a.Val) {
				return "", fmt.Errorf("unsupported or duplicate assignment to %q; use plain same-type row-local values", a.Name)
			}
			if err := checkWrittenColumn(s, t, c.Name); err != nil {
				return "", err
			}
			seen[pos] = true
			// All assignments see the same old tuple. CASE also retains the
			// original value when the WHERE predicate is UNKNOWN.
			out := base.TargetList[pos].GetResTarget()
			value := a.Val
			if u.WhereClause != nil {
				value = pg.MakeCaseExprNode(nil, []*pg.Node{pg.MakeCaseWhenNode(u.WhereClause, value, -1)}, -1)
				value.GetCaseExpr().Defresult = out.Val
			}
			out.Val = value
		}
	case stmt.GetDeleteStmt() != nil:
		d := stmt.GetDeleteStmt()
		if d.WithClause != nil || len(d.UsingClause) != 0 || d.ReturningClause != nil || !rowExpr(d.WhereClause) {
			return "", fmt.Errorf("expected row-local DELETE without WITH, USING or RETURNING")
		}
		if d.WhereClause == nil {
			base.WhereClause = pg.MakeAExprNode(pg.A_Expr_Kind_AEXPR_OP, []*pg.Node{pg.MakeStrNode("=")},
				pg.MakeAConstIntNode(1, -1), pg.MakeAConstIntNode(0, -1), -1)
		} else {
			// NOT alone would incorrectly discard rows for NULL predicates.
			base.WhereClause = &pg.Node{Node: &pg.Node_BooleanTest{BooleanTest: &pg.BooleanTest{
				Arg: d.WhereClause, Booltesttype: pg.BoolTestType_IS_NOT_TRUE,
			}}}
		}
	case stmt.GetInsertStmt() != nil:
		added, err := insertRows(stmt.GetInsertStmt(), t, s)
		if err != nil {
			return "", err
		}
		base = &pg.SelectStmt{Op: pg.SetOperation_SETOP_UNION, All: true, Larg: base, Rarg: added}
	}
	return selectSQL(base)
}

// A key conflict, failed CHECK or generated value is not equivalent to a
// successful write. Allow keys on untouched columns, not writes to them.
func checkWrittenColumn(s *schema.Schema, t *schema.Table, column string) error {
	for _, c := range s.Constraints {
		if !strings.EqualFold(c.Table, t.Name) || c.Kind == schema.ConstraintNotNull {
			continue
		}
		if c.Kind == schema.ConstraintCheck || slices.ContainsFunc(c.Columns, func(name string) bool { return strings.EqualFold(column, name) }) {
			return fmt.Errorf("cannot model writes to %q under %s constraints", column, c.Kind)
		}
	}
	return nil
}

// Restrict writes to values that don't need an assignment cast, default or
// nullable-to-NOT-NULL conversion. The SELECT frontend resolves references.
func canAssign(source *schema.Table, dst schema.Column, value *pg.Node) bool {
	if !rowExpr(value) {
		return false
	}
	if c := value.GetAConst(); c != nil {
		return (c.Isnull && dst.Nullable) || (c.GetIval() != nil && dst.Type == schema.TypeInt) ||
			(c.GetBoolval() != nil && dst.Type == schema.TypeBool) ||
			(c.GetSval() != nil && dst.Type == schema.TypeString && (dst.RawType == "" || strings.EqualFold(dst.RawType, "text")))
	}
	if ref := value.GetColumnRef(); ref != nil && source != nil {
		field := ref.Fields[len(ref.Fields)-1].GetString_().GetSval()
		c, _, ok := source.ColumnByName(field)
		return ok && c.Type == dst.Type && (dst.Nullable || !c.Nullable) && strings.EqualFold(c.RawType, dst.RawType)
	}
	if a := value.GetAExpr(); a != nil && dst.Type == schema.TypeInt {
		switch a.Name[0].GetString_().GetSval() {
		case "+", "-", "*":
			return (a.Lexpr == nil || canAssign(source, dst, a.Lexpr)) && canAssign(source, dst, a.Rexpr)
		}
	}
	if c := value.GetCaseExpr(); c != nil {
		for _, arm := range c.Args {
			if !canAssign(source, dst, arm.GetCaseWhen().Result) {
				return false
			}
		}
		if c.Defresult == nil {
			return dst.Nullable
		}
		return canAssign(source, dst, c.Defresult)
	}
	return false
}

func insertRows(ins *pg.InsertStmt, t *schema.Table, s *schema.Schema) (*pg.SelectStmt, error) {
	sel := ins.SelectStmt.GetSelectStmt()
	if ins.WithClause != nil || ins.OnConflictClause != nil || ins.ReturningClause != nil ||
		ins.Override != pg.OverridingKind_OVERRIDING_NOT_SET || !simpleSelect(sel) || !rowExpr(sel.WhereClause) {
		return nil, fmt.Errorf("expected plain INSERT ... VALUES or INSERT ... SELECT without WITH, ON CONFLICT, OVERRIDING or RETURNING")
	}
	n := len(t.Columns)
	if len(ins.Cols) != 0 && len(ins.Cols) != n {
		return nil, fmt.Errorf("INSERT must supply every target column")
	}
	order := make([]int, n)
	seen := make(map[int]bool)
	for i := range n {
		pos := i
		if len(ins.Cols) > 0 {
			a := ins.Cols[i].GetResTarget()
			c, idx, ok := t.ColumnByName(a.Name)
			if !ok || c.Name != a.Name || seen[idx] || len(a.Indirection) != 0 {
				return nil, fmt.Errorf("unsupported or duplicate INSERT column %q", a.Name)
			}
			pos = idx
		}
		if err := checkWrittenColumn(s, t, t.Columns[pos].Name); err != nil {
			return nil, err
		}
		seen[pos], order[i] = true, pos
	}
	var source *schema.Table
	if len(sel.FromClause) != 0 {
		r := sel.FromClause[0].GetRangeVar()
		if len(sel.FromClause) != 1 || !simpleRelation(r) {
			return nil, fmt.Errorf("INSERT ... SELECT requires one plain source table")
		}
		source, _ = s.TableByName(r.Relname)
		if source == nil {
			return nil, fmt.Errorf("unknown INSERT source %q", r.Relname)
		}
	}
	// Reorder each row into the target table's physical column order.
	reorder := func(row []*pg.Node, projection bool) ([]*pg.Node, error) {
		if len(row) != n {
			return nil, fmt.Errorf("INSERT requires %d explicit values per row", n)
		}
		cols := make([]*pg.Node, n)
		for i, pos := range order {
			v := row[i]
			if projection {
				v = v.GetResTarget().Val
			}
			if !canAssign(source, t.Columns[pos], v) {
				return nil, fmt.Errorf("unsupported value for INSERT column %q", t.Columns[pos].Name)
			}
			cols[pos] = row[i]
		}
		return cols, nil
	}
	if len(sel.ValuesLists) > 0 {
		for _, row := range sel.ValuesLists {
			cols, err := reorder(row.GetList().Items, false)
			if err != nil {
				return nil, err
			}
			row.GetList().Items = cols
		}
	} else {
		cols, err := reorder(sel.TargetList, true)
		if err != nil {
			return nil, err
		}
		sel.TargetList = cols
	}
	return sel, nil
}
