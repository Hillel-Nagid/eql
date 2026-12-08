package schema

import (
	"fmt"
	"strconv"
	"strings"

	pg_query "github.com/pganalyze/pg_query_go/v18"
	"github.com/pingcap/tidb/pkg/parser"
	"github.com/pingcap/tidb/pkg/parser/ast"
	"github.com/pingcap/tidb/pkg/parser/opcode"
	"github.com/pingcap/tidb/pkg/parser/test_driver"

	"sqleql/pkg/dialect"
)

// ParseDDL parses one or more CREATE TABLE statements in the given SQL dialect
// into a Schema with tables, columns, and VeriEQL-compatible integrity constraints.
// Non-fatal DDL limitations (e.g. unsupported CHECK expressions) are returned as warnings.
func ParseDDL(d dialect.Dialect, ddl string) (*Schema, []string, error) {
	if !d.Valid() {
		return nil, nil, fmt.Errorf("invalid dialect %q", d)
	}
	switch d {
	case dialect.MySQL:
		return parseMySQLDDL(ddl)
	case dialect.Postgres:
		return parsePostgresDDL(ddl)
	default:
		return nil, nil, fmt.Errorf("unsupported dialect %q", d)
	}
}

func parseMySQLDDL(ddl string) (*Schema, []string, error) {
	p := parser.New()
	stmts, _, err := p.Parse(ddl, "", "")
	if err != nil {
		return nil, nil, fmt.Errorf("mysql DDL syntax error: %w", err)
	}

	s := &Schema{}
	var warnings []string

	for _, stmt := range stmts {
		ct, ok := stmt.(*ast.CreateTableStmt)
		if !ok {
			warnings = append(warnings, fmt.Sprintf("ignored non-CREATE-TABLE statement %T in DDL", stmt))
			continue
		}
		tableName := ct.Table.Name.O
		tbl := Table{Name: tableName}

		for _, col := range ct.Cols {
			rawType := ""
			if col.Tp != nil {
				rawType = col.Tp.CompactStr()
			}
			c := Column{
				Name:     col.Name.Name.O,
				Type:     NormalizeSQLType(rawType),
				RawType:  rawType,
				Nullable: true,
			}
			c.BitWidth, c.Precision, c.Scale = ParseNumericSpec(rawType)
			if col.Tp != nil && c.Type == TypeFloat && col.Tp.GetFlen() > 0 && col.Tp.GetDecimal() >= 0 {
				upper := strings.ToUpper(rawType)
				if strings.HasPrefix(upper, "DECIMAL") || strings.HasPrefix(upper, "NUMERIC") || strings.HasPrefix(upper, "DEC") || strings.HasPrefix(upper, "FIXED") {
					c.Precision = col.Tp.GetFlen()
					c.Scale = col.Tp.GetDecimal()
				}
			}

			for _, opt := range col.Options {
				switch opt.Tp {
				case ast.ColumnOptionNotNull:
					c.Nullable = false
				case ast.ColumnOptionNull:
					c.Nullable = true
				case ast.ColumnOptionPrimaryKey:
					c.Nullable = false
					s.Constraints = append(s.Constraints, Constraint{
						Kind:    ConstraintPrimaryKey,
						Table:   tableName,
						Columns: []string{c.Name},
					})
				case ast.ColumnOptionUniqKey:
					s.Constraints = append(s.Constraints, Constraint{
						Kind:    ConstraintUnique,
						Table:   tableName,
						Columns: []string{c.Name},
					})
				case ast.ColumnOptionAutoIncrement:
					s.Constraints = append(s.Constraints, Constraint{
						Kind:       ConstraintAutoInc,
						Table:      tableName,
						Columns:    []string{c.Name},
						StartValue: 1,
					})
				case ast.ColumnOptionCheck:
					ce, ok := lowerMySQLCheckExpr(opt.Expr)
					if ok {
						s.Constraints = append(s.Constraints, Constraint{
							Kind:  ConstraintCheck,
							Table: tableName,
							Check: ce,
						})
					} else {
						warnings = append(warnings, fmt.Sprintf("skipped unsupported CHECK constraint on %s.%s", tableName, c.Name))
					}
				case ast.ColumnOptionReference:
					if opt.Refer != nil && opt.Refer.Table != nil && len(opt.Refer.IndexPartSpecifications) > 0 {
						refCols := make([]string, 0, len(opt.Refer.IndexPartSpecifications))
						for _, idx := range opt.Refer.IndexPartSpecifications {
							if idx.Column != nil {
								refCols = append(refCols, idx.Column.Name.O)
							}
						}
						if len(refCols) == 1 {
							s.Constraints = append(s.Constraints, Constraint{
								Kind:       ConstraintForeignKey,
								Table:      tableName,
								Columns:    []string{c.Name},
								RefTable:   opt.Refer.Table.Name.O,
								RefColumns: refCols,
							})
						}
					}
				}
			}
			tbl.Columns = append(tbl.Columns, c)
		}

		for _, con := range ct.Constraints {
			cols := make([]string, 0, len(con.Keys))
			for _, k := range con.Keys {
				if k.Column != nil {
					cols = append(cols, k.Column.Name.O)
				}
			}
			switch con.Tp {
			case ast.ConstraintPrimaryKey:
				if len(cols) > 0 {
					s.Constraints = append(s.Constraints, Constraint{
						Kind:    ConstraintPrimaryKey,
						Name:    con.Name,
						Table:   tableName,
						Columns: cols,
					})
				}
			case ast.ConstraintUniq, ast.ConstraintUniqKey, ast.ConstraintUniqIndex:
				if len(cols) > 0 {
					s.Constraints = append(s.Constraints, Constraint{
						Kind:    ConstraintUnique,
						Name:    con.Name,
						Table:   tableName,
						Columns: cols,
					})
				}
			case ast.ConstraintForeignKey:
				if con.Refer != nil && con.Refer.Table != nil {
					refCols := make([]string, 0, len(con.Refer.IndexPartSpecifications))
					for _, k := range con.Refer.IndexPartSpecifications {
						if k.Column != nil {
							refCols = append(refCols, k.Column.Name.O)
						}
					}
					if len(cols) > 0 && len(cols) == len(refCols) {
						s.Constraints = append(s.Constraints, Constraint{
							Kind:       ConstraintForeignKey,
							Name:       con.Name,
							Table:      tableName,
							Columns:    cols,
							RefTable:   con.Refer.Table.Name.O,
							RefColumns: refCols,
						})
					}
				}
			case ast.ConstraintCheck:
				ce, ok := lowerMySQLCheckExpr(con.Expr)
				if ok {
					s.Constraints = append(s.Constraints, Constraint{
						Kind:  ConstraintCheck,
						Name:  con.Name,
						Table: tableName,
						Check: ce,
					})
				} else {
					warnings = append(warnings, fmt.Sprintf("skipped unsupported table CHECK constraint %q on %s", con.Name, tableName))
				}
			}
		}

		s.Tables = append(s.Tables, tbl)
	}

	if err := s.Normalize(); err != nil {
		return nil, warnings, err
	}
	return s, warnings, nil
}

func lowerMySQLCheckExpr(e ast.ExprNode) (*CheckExpr, bool) {
	switch n := e.(type) {
	case *ast.ParenthesesExpr:
		return lowerMySQLCheckExpr(n.Expr)
	case *ast.BinaryOperationExpr:
		switch n.Op {
		case opcode.LogicAnd:
			l, lok := lowerMySQLCheckExpr(n.L)
			r, rok := lowerMySQLCheckExpr(n.R)
			if lok && rok {
				return &CheckExpr{Op: CheckAnd, Children: []*CheckExpr{l, r}}, true
			}
		case opcode.LogicOr:
			l, lok := lowerMySQLCheckExpr(n.L)
			r, rok := lowerMySQLCheckExpr(n.R)
			if lok && rok {
				return &CheckExpr{Op: CheckOr, Children: []*CheckExpr{l, r}}, true
			}
		case opcode.EQ, opcode.NE, opcode.LT, opcode.LE, opcode.GT, opcode.GE:
			op := mysqlCheckOp(n.Op)
			lCol, lIsCol := mysqlColName(n.L)
			rCol, rIsCol := mysqlColName(n.R)
			if lIsCol && rIsCol {
				return &CheckExpr{Op: op, Column: lCol, OtherCol: rCol}, true
			}
			if lIsCol {
				if lit, ok := mysqlCheckLit(n.R); ok {
					return &CheckExpr{Op: op, Column: lCol, Literal: lit}, true
				}
			}
			if rIsCol {
				if lit, ok := mysqlCheckLit(n.L); ok {
					return &CheckExpr{Op: flipCheckOp(op), Column: rCol, Literal: lit}, true
				}
			}
		}
	case *ast.UnaryOperationExpr:
		if n.Op == opcode.Not {
			c, ok := lowerMySQLCheckExpr(n.V)
			if ok {
				return &CheckExpr{Op: CheckNot, Children: []*CheckExpr{c}}, true
			}
		}
	case *ast.PatternInExpr:
		col, ok := mysqlColName(n.Expr)
		if !ok || n.Sel != nil {
			return nil, false
		}
		var lits []CheckLiteral
		for _, item := range n.List {
			lit, ok := mysqlCheckLit(item)
			if !ok {
				return nil, false
			}
			lits = append(lits, *lit)
		}
		ce := &CheckExpr{Op: CheckIn, Column: col, Literals: lits}
		if n.Not {
			return &CheckExpr{Op: CheckNot, Children: []*CheckExpr{ce}}, true
		}
		return ce, true
	case *ast.BetweenExpr:
		col, ok := mysqlColName(n.Expr)
		if !ok {
			return nil, false
		}
		lo, lok := mysqlCheckLit(n.Left)
		hi, hok := mysqlCheckLit(n.Right)
		if !lok || !hok {
			return nil, false
		}
		ce := &CheckExpr{Op: CheckBetween, Column: col, Low: lo, High: hi}
		if n.Not {
			return &CheckExpr{Op: CheckNot, Children: []*CheckExpr{ce}}, true
		}
		return ce, true
	case *ast.IsNullExpr:
		col, ok := mysqlColName(n.Expr)
		if !ok {
			return nil, false
		}
		if n.Not {
			return &CheckExpr{Op: CheckNotNull, Column: col}, true
		}
		return &CheckExpr{Op: CheckIsNull, Column: col}, true
	}
	return nil, false
}

func mysqlCheckOp(op opcode.Op) CheckOp {
	switch op {
	case opcode.EQ:
		return CheckEq
	case opcode.NE:
		return CheckNeq
	case opcode.LT:
		return CheckLt
	case opcode.LE:
		return CheckLte
	case opcode.GT:
		return CheckGt
	case opcode.GE:
		return CheckGte
	default:
		return ""
	}
}

func flipCheckOp(op CheckOp) CheckOp {
	switch op {
	case CheckLt:
		return CheckGt
	case CheckLte:
		return CheckGte
	case CheckGt:
		return CheckLt
	case CheckGte:
		return CheckLte
	default:
		return op
	}
}

func mysqlColName(e ast.ExprNode) (string, bool) {
	if c, ok := e.(*ast.ColumnNameExpr); ok && c.Name != nil {
		return c.Name.Name.O, true
	}
	return "", false
}

func mysqlCheckLit(e ast.ExprNode) (*CheckLiteral, bool) {
	switch n := e.(type) {
	case *ast.UnaryOperationExpr:
		if n.Op == opcode.Minus {
			lit, ok := mysqlCheckLit(n.V)
			if ok && lit.IsInt {
				lit.IntVal = -lit.IntVal
				return lit, true
			}
			if ok && lit.IsFloat {
				lit.FloatVal = -lit.FloatVal
				return lit, true
			}
		}
	case *test_driver.ValueExpr:
		switch n.Datum.Kind() {
		case test_driver.KindInt64:
			return &CheckLiteral{IsInt: true, IntVal: n.Datum.GetInt64()}, true
		case test_driver.KindUint64:
			return &CheckLiteral{IsInt: true, IntVal: int64(n.Datum.GetUint64())}, true
		case test_driver.KindFloat32, test_driver.KindFloat64:
			return &CheckLiteral{IsFloat: true, FloatVal: n.Datum.GetFloat64()}, true
		case test_driver.KindMysqlDecimal:
			f, err := strconv.ParseFloat(n.Datum.GetMysqlDecimal().String(), 64)
			if err == nil {
				return &CheckLiteral{IsFloat: true, FloatVal: f}, true
			}
		case test_driver.KindString:
			return &CheckLiteral{IsString: true, StrVal: n.Datum.GetString()}, true
		}
	}
	return nil, false
}

func parsePostgresDDL(ddl string) (*Schema, []string, error) {
	res, err := pg_query.Parse(ddl, pg_query.ParseDefault)
	if err != nil {
		return nil, nil, fmt.Errorf("postgres DDL syntax error: %w", err)
	}

	s := &Schema{}
	var warnings []string

	for _, raw := range res.Stmts {
		if raw.Stmt == nil {
			continue
		}
		cs := raw.Stmt.GetCreateStmt()
		if cs == nil {
			warnings = append(warnings, "ignored non-CREATE-TABLE statement in Postgres DDL")
			continue
		}
		tableName := cs.GetRelation().GetRelname()
		tbl := Table{Name: tableName}

		for _, elt := range cs.GetTableElts() {
			if col := elt.GetColumnDef(); col != nil {
				rawType := pgTypeName(col.GetTypeName())
				c := Column{
					Name:     col.GetColname(),
					Type:     NormalizeSQLType(rawType),
					RawType:  rawType,
					Nullable: !col.GetIsNotNull(),
				}
				c.BitWidth, c.Precision, c.Scale = ParseNumericSpec(rawType)
				if mods := col.GetTypeName().GetTypmods(); len(mods) > 0 && c.Type == TypeFloat {
					upper := strings.ToUpper(rawType)
					if upper == "NUMERIC" || upper == "DECIMAL" {
						if ac := mods[0].GetAConst(); ac != nil && ac.GetIval() != nil {
							c.Precision = int(ac.GetIval().GetIval())
						}
						if len(mods) >= 2 {
							if ac := mods[1].GetAConst(); ac != nil && ac.GetIval() != nil {
								c.Scale = int(ac.GetIval().GetIval())
							}
						}
					}
				}
				upperRaw := strings.ToUpper(rawType)
				if upperRaw == "SERIAL" || upperRaw == "BIGSERIAL" || upperRaw == "SMALLSERIAL" {
					c.Nullable = false
					s.Constraints = append(s.Constraints, Constraint{
						Kind:       ConstraintAutoInc,
						Table:      tableName,
						Columns:    []string{c.Name},
						StartValue: 1,
					})
				}
				for idx, cn := range col.GetConstraints() {
					con := cn.GetConstraint()
					if con == nil {
						continue
					}
					// PostgreSQL 18 represents `NOT ENFORCED` on column constraints as a
					// following CONSTR_ATTR_NOT_ENFORCED attribute node.
					notEnforced := con.GetSkipValidation() ||
						(idx+1 < len(col.GetConstraints()) &&
							col.GetConstraints()[idx+1].GetConstraint() != nil &&
							col.GetConstraints()[idx+1].GetConstraint().GetContype() == pg_query.ConstrType_CONSTR_ATTR_NOT_ENFORCED)
					if notEnforced {
						warnings = append(warnings, fmt.Sprintf("ignored NOT ENFORCED / NOT VALID constraint on %s.%s", tableName, c.Name))
						continue
					}
					switch con.GetContype() {
					case pg_query.ConstrType_CONSTR_NOTNULL:
						c.Nullable = false
					case pg_query.ConstrType_CONSTR_NULL:
						c.Nullable = true
					case pg_query.ConstrType_CONSTR_PRIMARY:
						c.Nullable = false
						s.Constraints = append(s.Constraints, Constraint{
							Kind:    ConstraintPrimaryKey,
							Name:    con.GetConname(),
							Table:   tableName,
							Columns: []string{c.Name},
						})
					case pg_query.ConstrType_CONSTR_UNIQUE:
						s.Constraints = append(s.Constraints, Constraint{
							Kind:             ConstraintUnique,
							Name:             con.GetConname(),
							Table:            tableName,
							Columns:          []string{c.Name},
							NullsNotDistinct: con.GetNullsNotDistinct(),
						})
					case pg_query.ConstrType_CONSTR_IDENTITY:
						c.Nullable = false
						s.Constraints = append(s.Constraints, Constraint{
							Kind:       ConstraintAutoInc,
							Name:       con.GetConname(),
							Table:      tableName,
							Columns:    []string{c.Name},
							StartValue: 1,
						})
					case pg_query.ConstrType_CONSTR_FOREIGN:
						refCols := pgStringNodes(con.GetPkAttrs())
						if con.GetPktable() != nil && len(refCols) == 1 {
							s.Constraints = append(s.Constraints, Constraint{
								Kind:       ConstraintForeignKey,
								Name:       con.GetConname(),
								Table:      tableName,
								Columns:    []string{c.Name},
								RefTable:   con.GetPktable().GetRelname(),
								RefColumns: refCols,
							})
						}
					case pg_query.ConstrType_CONSTR_CHECK:
						ce, ok := lowerPGCheckExpr(con.GetRawExpr())
						if ok {
							s.Constraints = append(s.Constraints, Constraint{
								Kind:  ConstraintCheck,
								Name:  con.GetConname(),
								Table: tableName,
								Check: ce,
							})
						} else {
							warnings = append(warnings, fmt.Sprintf("skipped unsupported CHECK constraint on %s.%s", tableName, c.Name))
						}
					}
				}
				tbl.Columns = append(tbl.Columns, c)
			} else if con := elt.GetConstraint(); con != nil {
				if con.GetSkipValidation() ||
					((con.GetContype() == pg_query.ConstrType_CONSTR_CHECK || con.GetContype() == pg_query.ConstrType_CONSTR_FOREIGN) && !con.GetIsEnforced()) {
					warnings = append(warnings, fmt.Sprintf("ignored NOT ENFORCED / NOT VALID table constraint %q on %s", con.GetConname(), tableName))
					continue
				}
				if con.GetWithoutOverlaps() || con.GetFkWithPeriod() || con.GetPkWithPeriod() {
					warnings = append(warnings, fmt.Sprintf("ignored PostgreSQL 18 temporal WITHOUT OVERLAPS/PERIOD constraint %q on %s", con.GetConname(), tableName))
					continue
				}
				switch con.GetContype() {
				case pg_query.ConstrType_CONSTR_PRIMARY:
					cols := pgStringNodes(con.GetKeys())
					if len(cols) > 0 {
						s.Constraints = append(s.Constraints, Constraint{
							Kind:    ConstraintPrimaryKey,
							Name:    con.GetConname(),
							Table:   tableName,
							Columns: cols,
						})
					}
				case pg_query.ConstrType_CONSTR_UNIQUE:
					cols := pgStringNodes(con.GetKeys())
					if len(cols) > 0 {
						s.Constraints = append(s.Constraints, Constraint{
							Kind:             ConstraintUnique,
							Name:             con.GetConname(),
							Table:            tableName,
							Columns:          cols,
							NullsNotDistinct: con.GetNullsNotDistinct(),
						})
					}
				case pg_query.ConstrType_CONSTR_FOREIGN:
					cols := pgStringNodes(con.GetFkAttrs())
					refCols := pgStringNodes(con.GetPkAttrs())
					if con.GetPktable() != nil && len(cols) > 0 && len(cols) == len(refCols) {
						s.Constraints = append(s.Constraints, Constraint{
							Kind:       ConstraintForeignKey,
							Name:       con.GetConname(),
							Table:      tableName,
							Columns:    cols,
							RefTable:   con.GetPktable().GetRelname(),
							RefColumns: refCols,
						})
					}
				case pg_query.ConstrType_CONSTR_CHECK:
					ce, ok := lowerPGCheckExpr(con.GetRawExpr())
					if ok {
						s.Constraints = append(s.Constraints, Constraint{
							Kind:  ConstraintCheck,
							Name:  con.GetConname(),
							Table: tableName,
							Check: ce,
						})
					} else {
						warnings = append(warnings, fmt.Sprintf("skipped unsupported table CHECK constraint %q on %s", con.GetConname(), tableName))
					}
				}
			}
		}

		s.Tables = append(s.Tables, tbl)
	}

	if err := s.Normalize(); err != nil {
		return nil, warnings, err
	}
	return s, warnings, nil
}

func pgTypeName(tn *pg_query.TypeName) string {
	if tn == nil {
		return ""
	}
	parts := pgStringNodes(tn.GetNames())
	if len(parts) == 0 {
		return ""
	}
	// Strip pg_catalog prefix.
	if len(parts) == 2 && parts[0] == "pg_catalog" {
		return parts[1]
	}
	return strings.Join(parts, ".")
}

func pgStringNodes(nodes []*pg_query.Node) []string {
	out := make([]string, 0, len(nodes))
	for _, n := range nodes {
		if s := n.GetString_(); s != nil {
			out = append(out, s.GetSval())
		}
	}
	return out
}

func lowerPGCheckExpr(n *pg_query.Node) (*CheckExpr, bool) {
	if n == nil {
		return nil, false
	}
	if be := n.GetBoolExpr(); be != nil {
		switch be.GetBoolop() {
		case pg_query.BoolExprType_AND_EXPR:
			var children []*CheckExpr
			for _, a := range be.GetArgs() {
				c, ok := lowerPGCheckExpr(a)
				if !ok {
					return nil, false
				}
				children = append(children, c)
			}
			return &CheckExpr{Op: CheckAnd, Children: children}, true
		case pg_query.BoolExprType_OR_EXPR:
			var children []*CheckExpr
			for _, a := range be.GetArgs() {
				c, ok := lowerPGCheckExpr(a)
				if !ok {
					return nil, false
				}
				children = append(children, c)
			}
			return &CheckExpr{Op: CheckOr, Children: children}, true
		case pg_query.BoolExprType_NOT_EXPR:
			if len(be.GetArgs()) == 1 {
				c, ok := lowerPGCheckExpr(be.GetArgs()[0])
				if ok {
					return &CheckExpr{Op: CheckNot, Children: []*CheckExpr{c}}, true
				}
			}
		}
	}
	if nt := n.GetNullTest(); nt != nil {
		col, ok := pgColName(nt.GetArg())
		if !ok {
			return nil, false
		}
		if nt.GetNulltesttype() == pg_query.NullTestType_IS_NULL {
			return &CheckExpr{Op: CheckIsNull, Column: col}, true
		}
		return &CheckExpr{Op: CheckNotNull, Column: col}, true
	}
	if ae := n.GetAExpr(); ae != nil {
		switch ae.GetKind() {
		case pg_query.A_Expr_Kind_AEXPR_OP:
			opName := strings.Join(pgStringNodes(ae.GetName()), "")
			op, ok := pgCheckOp(opName)
			if !ok {
				return nil, false
			}
			lCol, lIsCol := pgColName(ae.GetLexpr())
			rCol, rIsCol := pgColName(ae.GetRexpr())
			if lIsCol && rIsCol {
				return &CheckExpr{Op: op, Column: lCol, OtherCol: rCol}, true
			}
			if lIsCol {
				if lit, ok := pgCheckLit(ae.GetRexpr()); ok {
					return &CheckExpr{Op: op, Column: lCol, Literal: lit}, true
				}
			}
			if rIsCol {
				if lit, ok := pgCheckLit(ae.GetLexpr()); ok {
					return &CheckExpr{Op: flipCheckOp(op), Column: rCol, Literal: lit}, true
				}
			}
		case pg_query.A_Expr_Kind_AEXPR_IN:
			col, ok := pgColName(ae.GetLexpr())
			if !ok {
				return nil, false
			}
			lst := ae.GetRexpr().GetList()
			if lst == nil {
				return nil, false
			}
			var lits []CheckLiteral
			for _, item := range lst.GetItems() {
				lit, ok := pgCheckLit(item)
				if !ok {
					return nil, false
				}
				lits = append(lits, *lit)
			}
			ce := &CheckExpr{Op: CheckIn, Column: col, Literals: lits}
			opName := strings.Join(pgStringNodes(ae.GetName()), "")
			if opName == "<>" {
				return &CheckExpr{Op: CheckNot, Children: []*CheckExpr{ce}}, true
			}
			return ce, true
		case pg_query.A_Expr_Kind_AEXPR_BETWEEN, pg_query.A_Expr_Kind_AEXPR_NOT_BETWEEN:
			col, ok := pgColName(ae.GetLexpr())
			if !ok {
				return nil, false
			}
			lst := ae.GetRexpr().GetList()
			if lst == nil || len(lst.GetItems()) != 2 {
				return nil, false
			}
			lo, lok := pgCheckLit(lst.GetItems()[0])
			hi, hok := pgCheckLit(lst.GetItems()[1])
			if !lok || !hok {
				return nil, false
			}
			ce := &CheckExpr{Op: CheckBetween, Column: col, Low: lo, High: hi}
			if ae.GetKind() == pg_query.A_Expr_Kind_AEXPR_NOT_BETWEEN {
				return &CheckExpr{Op: CheckNot, Children: []*CheckExpr{ce}}, true
			}
			return ce, true
		}
	}
	return nil, false
}

func pgCheckOp(s string) (CheckOp, bool) {
	switch s {
	case "=":
		return CheckEq, true
	case "<>", "!=":
		return CheckNeq, true
	case "<":
		return CheckLt, true
	case "<=":
		return CheckLte, true
	case ">":
		return CheckGt, true
	case ">=":
		return CheckGte, true
	default:
		return "", false
	}
}

func pgColName(n *pg_query.Node) (string, bool) {
	if cr := n.GetColumnRef(); cr != nil {
		parts := pgStringNodes(cr.GetFields())
		if len(parts) > 0 {
			return parts[len(parts)-1], true
		}
	}
	return "", false
}

func pgCheckLit(n *pg_query.Node) (*CheckLiteral, bool) {
	if n == nil {
		return nil, false
	}
	if ae := n.GetAExpr(); ae != nil && ae.GetLexpr() == nil {
		op := strings.Join(pgStringNodes(ae.GetName()), "")
		if op == "-" {
			lit, ok := pgCheckLit(ae.GetRexpr())
			if ok && lit.IsInt {
				lit.IntVal = -lit.IntVal
				return lit, true
			}
			if ok && lit.IsFloat {
				lit.FloatVal = -lit.FloatVal
				return lit, true
			}
		}
	}
	if ac := n.GetAConst(); ac != nil {
		if iv := ac.GetIval(); iv != nil {
			return &CheckLiteral{IsInt: true, IntVal: int64(iv.GetIval())}, true
		}
		if fv := ac.GetFval(); fv != nil {
			f, err := strconv.ParseFloat(fv.GetFval(), 64)
			if err == nil {
				return &CheckLiteral{IsFloat: true, FloatVal: f}, true
			}
		}
		if sv := ac.GetSval(); sv != nil {
			return &CheckLiteral{IsString: true, StrVal: sv.GetSval()}, true
		}
		if bv := ac.GetBoolval(); bv != nil {
			return &CheckLiteral{IsBool: true, BoolVal: bv.GetBoolval()}, true
		}
	}
	return nil, false
}
