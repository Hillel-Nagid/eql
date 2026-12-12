package schema

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	pg_query "github.com/pganalyze/pg_query_go/v18"
	"github.com/pingcap/tidb/pkg/parser"
	"github.com/pingcap/tidb/pkg/parser/ast"
	"github.com/pingcap/tidb/pkg/parser/mysql"
	"github.com/pingcap/tidb/pkg/parser/opcode"
	"github.com/pingcap/tidb/pkg/parser/test_driver"

	"eql/pkg/dialect"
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
	s := &ddlState{Schema: Schema{Dialect: dialect.MySQL}}
	p := parser.New()
	stmts, _, err := p.Parse(ddl, "", "")
	if err != nil {
		stripped, skipped, stripErr := stripMySQLRoutines(ddl)
		if stripErr != nil {
			return nil, nil, stripErr
		}
		if skipped {
			s.warn("ignored mysqldump DELIMITER blocks (routines and triggers)")
			stmts, _, err = p.Parse(stripped, "", "")
		}
	}
	if err != nil {
		return nil, nil, fmt.Errorf("mysql DDL syntax error: %w", err)
	}

	collations := make(map[string]string)

	for _, stmt := range stmts {
		switch st := stmt.(type) {
		case *ast.CreateTableStmt:
			if err := s.scope(st.Table.Schema.O); err != nil {
				return nil, s.warnings, err
			}
			tableName := st.Table.Name.O
			if _, ok := s.TableByName(tableName); ok && st.IfNotExists {
				continue
			}
			tableCollate := ""
			for _, opt := range st.Options {
				if opt.Tp == ast.TableOptionCollate && opt.StrValue != "" {
					tableCollate = opt.StrValue
				}
			}
			collations[tableName] = tableCollate
			tbl := Table{Name: tableName}

			for _, col := range st.Cols {
				c := parseMySQLColumnDef(col, tableName, tableCollate, s)
				tbl.Columns = append(tbl.Columns, c)
			}

			for _, con := range st.Constraints {
				parseMySQLTableConstraint(con, tableName, s)
			}

			s.Tables = append(s.Tables, tbl)

		case *ast.AlterTableStmt:
			if st.Table == nil {
				continue
			}
			if err := s.scope(st.Table.Schema.O); err != nil {
				return nil, s.warnings, err
			}
			tableName := st.Table.Name.O
			tbl, ok := s.TableByName(tableName)
			if !ok {
				s.warn("ignored ALTER TABLE on unknown table %q", tableName)
				continue
			}
			for _, spec := range st.Specs {
				switch spec.Tp {
				case ast.AlterTableAddConstraint:
					if spec.Constraint != nil {
						parseMySQLTableConstraint(spec.Constraint, tbl.Name, s)
					}
				case ast.AlterTableAddColumns, ast.AlterTableModifyColumn, ast.AlterTableChangeColumn:
					for _, col := range spec.NewColumns {
						oldName := col.Name.Name.O
						if spec.Tp == ast.AlterTableChangeColumn && spec.OldColumnName != nil {
							oldName = spec.OldColumnName.Name.O
						}
						_, idx, found := tbl.ColumnByName(oldName)
						if found && spec.IfNotExists {
							continue
						}
						if found && spec.Tp != ast.AlterTableAddColumns {
							s.dropColumnConstraint(tbl.Name, oldName, ConstraintAutoInc)
							s.changeColumn(tbl, oldName, col.Name.Name.O)
							tbl.Columns = slices.Delete(tbl.Columns, idx, idx+1)
						} else {
							idx = len(tbl.Columns)
						}
						if pos := spec.Position; pos != nil {
							switch pos.Tp {
							case ast.ColumnPositionFirst:
								idx = 0
							case ast.ColumnPositionAfter:
								if _, j, ok := tbl.ColumnByName(pos.RelativeColumn.Name.O); ok {
									idx = j + 1
								}
							}
						}
						c := parseMySQLColumnDef(col, tbl.Name, collations[tbl.Name], s)
						tbl.Columns = slices.Insert(tbl.Columns, idx, c)
					}
					for _, con := range spec.NewConstraints {
						parseMySQLTableConstraint(con, tbl.Name, s)
					}
				case ast.AlterTableDropColumn:
					if spec.OldColumnName != nil {
						s.changeColumn(tbl, spec.OldColumnName.Name.O, "")
					}
				case ast.AlterTableRenameColumn:
					s.changeColumn(tbl, spec.OldColumnName.Name.O, spec.NewColumnName.Name.O)
				case ast.AlterTableRenameIndex:
					if k := s.named(tbl.Name, spec.FromKey.O, ConstraintUnique); k != nil {
						k.Name = spec.ToKey.O
					}
				case ast.AlterTableRenameTable:
					if err := s.scope(spec.NewTable.Schema.O); err != nil {
						return nil, s.warnings, err
					}
					collations[spec.NewTable.Name.O] = collations[tbl.Name]
					s.renameTable(tbl.Name, spec.NewTable.Name.O)
				case ast.AlterTableDropPrimaryKey:
					s.dropKey(tbl.Name, "PRIMARY", ConstraintPrimaryKey, false)
				case ast.AlterTableDropIndex:
					s.dropKey(tbl.Name, spec.Name, ConstraintUnique, false)
				case ast.AlterTableDropForeignKey:
					s.dropKey(tbl.Name, spec.Name, ConstraintForeignKey, false)
				case ast.AlterTableDropCheck:
					// The parser uses the same node for DROP CONSTRAINT.
					kind := ConstraintKind("")
					if s.named(tbl.Name, spec.Constraint.Name, ConstraintCheck) != nil {
						kind = ConstraintCheck
					}
					s.dropKey(tbl.Name, spec.Constraint.Name, kind, false)
				case ast.AlterTableAlterCheck:
					if k := s.named(tbl.Name, spec.Constraint.Name, ConstraintCheck); k != nil {
						k.disabled = !spec.Constraint.Enforced
					} else {
						s.warn("ignored ALTER CHECK on unknown constraint %q", spec.Constraint.Name)
					}
				case ast.AlterTableOption:
					for _, opt := range spec.Options {
						if opt.Tp == ast.TableOptionCollate {
							collations[tbl.Name] = opt.StrValue
						}
					}
				}
			}

		case *ast.CreateIndexStmt:
			if st.KeyType == ast.IndexKeyTypeUnique && st.Table != nil {
				if err := s.scope(st.Table.Schema.O); err != nil {
					return nil, s.warnings, err
				}
				if tbl, ok := s.TableByName(st.Table.Name.O); ok {
					parseMySQLTableConstraint(&ast.Constraint{Tp: ast.ConstraintUniqIndex, Name: st.IndexName, Keys: st.IndexPartSpecifications}, tbl.Name, s)
				}
			}
		case *ast.DropTableStmt:
			for _, t := range st.Tables {
				if err := s.scope(t.Schema.O); err != nil {
					return nil, s.warnings, err
				}
				s.dropTable(t.Name.O)
			}
		case *ast.DropIndexStmt:
			if err := s.scope(st.Table.Schema.O); err != nil {
				return nil, s.warnings, err
			}
			s.dropKey(st.Table.Name.O, st.IndexName, ConstraintUnique, false)
		case *ast.RenameTableStmt:
			for _, r := range st.TableToTables {
				for _, t := range []*ast.TableName{r.OldTable, r.NewTable} {
					if err := s.scope(t.Schema.O); err != nil {
						return nil, s.warnings, err
					}
				}
				collations[r.NewTable.Name.O] = collations[r.OldTable.Name.O]
				s.renameTable(r.OldTable.Name.O, r.NewTable.Name.O)
			}
		case *ast.UseStmt:
			if err := s.scope(st.DBName); err != nil {
				return nil, s.warnings, err
			}
		case *ast.SetStmt, *ast.CreateDatabaseStmt, *ast.LockTablesStmt, *ast.UnlockTablesStmt, *ast.InsertStmt:
			// Benign migration/dump session statements; ignore silently.

		default:
			s.warn("ignored non-CREATE-TABLE statement %T in DDL", stmt)
		}
	}

	return s.finish()
}

func parseMySQLColumnDef(col *ast.ColumnDef, tableName, defaultCollate string, s *ddlState) Column {
	rawType := ""
	colCollate := ""
	if col.Tp != nil {
		rawType = col.Tp.CompactStr()
		if mysql.HasUnsignedFlag(col.Tp.GetFlag()) {
			rawType += " unsigned"
		}
		colCollate = col.Tp.GetCollate()
	}
	c := Column{
		Name:      col.Name.Name.O,
		Type:      NormalizeSQLType(rawType),
		RawType:   rawType,
		Nullable:  true,
		Unsigned:  col.Tp != nil && mysql.HasUnsignedFlag(col.Tp.GetFlag()),
		Collation: colCollate,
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
		case ast.ColumnOptionCollate:
			if opt.StrValue != "" {
				c.Collation = opt.StrValue
			}
		case ast.ColumnOptionPrimaryKey:
			c.Nullable = false
			s.add(Constraint{
				Kind:    ConstraintPrimaryKey,
				Table:   tableName,
				Columns: []string{c.Name},
			})
		case ast.ColumnOptionUniqKey:
			s.add(Constraint{
				Kind:    ConstraintUnique,
				Table:   tableName,
				Columns: []string{c.Name},
			})
		case ast.ColumnOptionAutoIncrement:
			c.Nullable = false
			s.add(Constraint{
				Kind:       ConstraintAutoInc,
				Table:      tableName,
				Columns:    []string{c.Name},
				StartValue: 1,
			})
		case ast.ColumnOptionCheck:
			parseMySQLTableConstraint(&ast.Constraint{Tp: ast.ConstraintCheck, Name: opt.ConstraintName, Expr: opt.Expr, Enforced: opt.Enforced}, tableName, s)
		case ast.ColumnOptionReference:
			s.warn("MySQL 8.0 ignores inline REFERENCES on %s.%s", tableName, c.Name)
		}
	}
	if c.Collation == "" && c.Type == TypeString && defaultCollate != "" {
		c.Collation = defaultCollate
	}
	return c
}

func parseMySQLTableConstraint(con *ast.Constraint, tableName string, s *ddlState) {
	cols := make([]string, 0, len(con.Keys))
	for _, k := range con.Keys {
		if k.Column == nil || k.Expr != nil || k.Length > 0 {
			switch con.Tp {
			case ast.ConstraintPrimaryKey, ast.ConstraintUniq, ast.ConstraintUniqKey, ast.ConstraintUniqIndex, ast.ConstraintForeignKey:
				s.warn("skipped expression or prefix key %q on %s", con.Name, tableName)
			}
			return
		}
		cols = append(cols, k.Column.Name.O)
	}
	switch con.Tp {
	case ast.ConstraintPrimaryKey:
		if len(cols) > 0 {
			s.add(Constraint{
				Kind:    ConstraintPrimaryKey,
				Name:    "PRIMARY",
				Table:   tableName,
				Columns: cols,
			})
		}
	case ast.ConstraintUniq, ast.ConstraintUniqKey, ast.ConstraintUniqIndex:
		if len(cols) > 0 {
			s.add(Constraint{
				Kind:    ConstraintUnique,
				Name:    con.Name,
				Table:   tableName,
				Columns: cols,
			})
		}
	case ast.ConstraintForeignKey:
		if con.Refer != nil && con.Refer.Table != nil {
			if ns := con.Refer.Table.Schema.O; ns != "" && ns != s.Namespace {
				s.warn("skipped foreign key %q on %s referencing a table outside the schema", con.Name, tableName)
				return
			}
			refCols := make([]string, 0, len(con.Refer.IndexPartSpecifications))
			for _, k := range con.Refer.IndexPartSpecifications {
				if k.Column != nil {
					refCols = append(refCols, k.Column.Name.O)
				}
			}
			if len(cols) > 0 && len(cols) == len(refCols) {
				s.add(Constraint{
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
			s.add(Constraint{
				Kind:  ConstraintCheck,
				Name:  con.Name,
				Table: tableName,
				Check: ce,
			}).disabled = !con.Enforced
		} else {
			s.warn("skipped unsupported CHECK constraint %q on %s", con.Name, tableName)
		}
	}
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
			if ok && lit.Exact != "" {
				lit.Exact = negateNumber(lit.Exact)
				return lit, true
			}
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
			if n.Datum.GetUint64() > 1<<63-1 {
				return &CheckLiteral{IsInt: true, Exact: strconv.FormatUint(n.Datum.GetUint64(), 10)}, true
			}
			return &CheckLiteral{IsInt: true, IntVal: int64(n.Datum.GetUint64())}, true
		case test_driver.KindFloat32, test_driver.KindFloat64:
			return &CheckLiteral{IsFloat: true, FloatVal: n.Datum.GetFloat64()}, true
		case test_driver.KindMysqlDecimal:
			return &CheckLiteral{IsFloat: true, Exact: n.Datum.GetMysqlDecimal().String()}, true
		case test_driver.KindString:
			return &CheckLiteral{IsString: true, StrVal: n.Datum.GetString()}, true
		}
	}
	return nil, false
}

func parsePostgresDDL(ddl string) (*Schema, []string, error) {
	res, err := parsePGDump(ddl)
	if err != nil {
		return nil, nil, fmt.Errorf("postgres DDL syntax error: %w", err)
	}

	s := &ddlState{Schema: Schema{Dialect: dialect.Postgres, Namespace: "public"}}
	explicitNamespace := false
	scope := func(ns string) error {
		if ns != "" && !explicitNamespace && len(s.Tables) == 0 {
			s.Namespace = ns
			explicitNamespace = true
		}
		return s.scope(ns)
	}

	for _, raw := range res.Stmts {
		if raw.Stmt == nil {
			continue
		}
		if set := raw.Stmt.GetVariableSetStmt(); set != nil && set.GetName() == "search_path" && len(set.GetArgs()) > 0 {
			if err := scope(set.GetArgs()[0].GetAConst().GetSval().GetSval()); err != nil {
				return nil, s.warnings, err
			}
			continue
		}
		if drop := raw.Stmt.GetDropStmt(); drop != nil {
			for _, obj := range drop.GetObjects() {
				parts := pgStringNodes(obj.GetList().GetItems())
				if len(parts) == 0 {
					continue
				}
				if len(parts) > 1 && parts[len(parts)-2] != s.Namespace {
					continue
				}
				name := parts[len(parts)-1]
				switch drop.GetRemoveType() {
				case pg_query.ObjectType_OBJECT_TABLE:
					s.dropTable(name)
				case pg_query.ObjectType_OBJECT_INDEX:
					s.dropKey("", name, ConstraintUnique, drop.GetBehavior() == pg_query.DropBehavior_DROP_CASCADE)
				}
			}
			continue
		}
		if rename := raw.Stmt.GetRenameStmt(); rename != nil && rename.GetRelation() != nil {
			rel := rename.GetRelation()
			if err := scope(rel.GetSchemaname()); err != nil {
				return nil, s.warnings, err
			}
			name := rel.GetRelname()
			switch rename.GetRenameType() {
			case pg_query.ObjectType_OBJECT_TABLE:
				s.renameTable(name, rename.GetNewname())
			case pg_query.ObjectType_OBJECT_COLUMN:
				if tbl, ok := s.TableByName(name); ok {
					s.changeColumn(tbl, rename.GetSubname(), rename.GetNewname())
				}
			case pg_query.ObjectType_OBJECT_TABCONSTRAINT:
				if k := s.named(name, rename.GetSubname(), ""); k != nil {
					k.Name = rename.GetNewname()
				}
			case pg_query.ObjectType_OBJECT_INDEX:
				if k := s.named("", name, ConstraintUnique); k != nil {
					k.Name = rename.GetNewname()
				}
			}
			continue
		}
		if cs := raw.Stmt.GetCreateStmt(); cs != nil {
			if err := scope(cs.GetRelation().GetSchemaname()); err != nil {
				return nil, s.warnings, err
			}
			tableName := cs.GetRelation().GetRelname()
			if _, ok := s.TableByName(tableName); ok && cs.GetIfNotExists() {
				continue
			}
			tbl := Table{Name: tableName}

			for _, elt := range cs.GetTableElts() {
				if col := elt.GetColumnDef(); col != nil {
					c := parsePostgresColumnDef(col, tableName, s)
					tbl.Columns = append(tbl.Columns, c)
				} else if con := elt.GetConstraint(); con != nil {
					parsePostgresConstraint(con, tableName, "", s)
				}
			}

			s.Tables = append(s.Tables, tbl)
			continue
		}

		if at := raw.Stmt.GetAlterTableStmt(); at != nil && at.GetRelation() != nil {
			if err := scope(at.GetRelation().GetSchemaname()); err != nil {
				return nil, s.warnings, err
			}
			tableName := at.GetRelation().GetRelname()
			tbl, ok := s.TableByName(tableName)
			if !ok {
				// Ignore ALTER TABLE ... OWNER TO or statements targeting unparsed tables gracefully.
				hasSchemaChange := false
				for _, cn := range at.GetCmds() {
					cmd := cn.GetAlterTableCmd()
					if cmd == nil {
						continue
					}
					switch cmd.GetSubtype() {
					case pg_query.AlterTableType_AT_AddConstraint,
						pg_query.AlterTableType_AT_SetNotNull,
						pg_query.AlterTableType_AT_DropNotNull,
						pg_query.AlterTableType_AT_AddColumn,
						pg_query.AlterTableType_AT_AlterColumnType:
						hasSchemaChange = true
					}
				}
				if hasSchemaChange {
					s.warn("ignored ALTER TABLE on unknown table %q", tableName)
				}
				continue
			}

			for _, cn := range at.GetCmds() {
				cmd := cn.GetAlterTableCmd()
				if cmd == nil {
					continue
				}
				switch cmd.GetSubtype() {
				case pg_query.AlterTableType_AT_AddConstraint:
					if con := cmd.GetDef().GetConstraint(); con != nil {
						parsePostgresConstraint(con, tbl.Name, "", s)
					}
				case pg_query.AlterTableType_AT_DropConstraint:
					s.dropKey(tbl.Name, cmd.GetName(), "", cmd.GetBehavior() == pg_query.DropBehavior_DROP_CASCADE)
				case pg_query.AlterTableType_AT_AlterConstraint:
					alter := cmd.GetDef().GetAtalterConstraint()
					if alter.GetAlterEnforceability() {
						if k := s.named(tbl.Name, alter.GetConname(), ""); k != nil {
							k.disabled = !alter.GetIsEnforced()
						} else {
							s.warn("ignored ALTER on unknown constraint %q", alter.GetConname())
						}
					}
				case pg_query.AlterTableType_AT_ValidateConstraint:
					if k := s.named(tbl.Name, cmd.GetName(), ""); k != nil {
						k.unvalidated = false
					}
				case pg_query.AlterTableType_AT_SetNotNull:
					if c, _, found := tbl.ColumnByName(cmd.GetName()); found {
						c.Nullable = false
						s.dropColumnConstraint(tbl.Name, c.Name, ConstraintNotNull)
						s.add(Constraint{Kind: ConstraintNotNull, Table: tbl.Name, Columns: []string{c.Name}})
					}
				case pg_query.AlterTableType_AT_DropNotNull:
					if c, _, found := tbl.ColumnByName(cmd.GetName()); found {
						c.Nullable = true
						s.dropColumnConstraint(tbl.Name, c.Name, ConstraintNotNull)
					}
				case pg_query.AlterTableType_AT_AddIdentity:
					if c, _, found := tbl.ColumnByName(cmd.GetName()); found {
						c.Nullable = false
						s.add(Constraint{Kind: ConstraintAutoInc, Table: tbl.Name, Columns: []string{c.Name}, StartValue: 1})
					}
				case pg_query.AlterTableType_AT_DropIdentity, pg_query.AlterTableType_AT_ColumnDefault:
					s.dropColumnConstraint(tbl.Name, cmd.GetName(), ConstraintAutoInc)
					if pgNextval(cmd.GetDef()) {
						s.add(Constraint{Kind: ConstraintAutoInc, Table: tbl.Name, Columns: []string{cmd.GetName()}, StartValue: 1})
					}
				case pg_query.AlterTableType_AT_AddColumn:
					if col := cmd.GetDef().GetColumnDef(); col != nil {
						if _, _, found := tbl.ColumnByName(col.GetColname()); found && cmd.GetMissingOk() {
							continue
						}
						tbl.Columns = append(tbl.Columns, parsePostgresColumnDef(col, tbl.Name, s))
					}
				case pg_query.AlterTableType_AT_AlterColumnType:
					if col := cmd.GetDef().GetColumnDef(); col != nil {
						if existing, _, found := tbl.ColumnByName(cmd.GetName()); found {
							rawType := pgTypeName(col.GetTypeName())
							existing.Type = NormalizeSQLType(rawType)
							existing.RawType = rawType
							existing.BitWidth, existing.Precision, existing.Scale = ParseNumericSpec(rawType)
							applyPGNumericTypmods(col.GetTypeName(), rawType, existing)
							existing.Collation = pgExtractCollation(col.GetCollClause())
						}
					}
				case pg_query.AlterTableType_AT_DropColumn:
					s.changeColumn(tbl, cmd.GetName(), "")
				}
			}
			continue
		}

		if is := raw.Stmt.GetIndexStmt(); is != nil {
			// Non-partial CREATE UNIQUE INDEX on plain columns acts as a UNIQUE constraint.
			if is.GetUnique() && is.GetRelation() != nil {
				if err := scope(is.GetRelation().GetSchemaname()); err != nil {
					return nil, s.warnings, err
				}
				if tbl, ok := s.TableByName(is.GetRelation().GetRelname()); ok {
					cols := make([]string, 0, len(is.GetIndexParams()))
					allCols := is.GetWhereClause() == nil
					for _, pn := range is.GetIndexParams() {
						elem := pn.GetIndexElem()
						if elem == nil || elem.GetName() == "" || elem.GetExpr() != nil || len(elem.GetCollation()) != 0 || len(elem.GetOpclass()) != 0 {
							allCols = false
							break
						}
						cols = append(cols, elem.GetName())
					}
					if allCols && len(cols) > 0 {
						name := is.GetIdxname()
						if name == "" {
							name = tbl.Name + "_" + strings.Join(cols, "_") + "_idx"
						}
						s.add(Constraint{
							Kind:             ConstraintUnique,
							Name:             name,
							Table:            tbl.Name,
							Columns:          cols,
							NullsNotDistinct: is.GetNullsNotDistinct(),
						})
					} else {
						s.warn("skipped unsupported unique index %q on %s", is.GetIdxname(), tbl.Name)
					}
				}
			}
			continue
		}

		// Benign pg_dump / migration statements: ignore silently.
		if raw.Stmt.GetVariableSetStmt() != nil ||
			raw.Stmt.GetSelectStmt() != nil ||
			raw.Stmt.GetInsertStmt() != nil ||
			raw.Stmt.GetCommentStmt() != nil ||
			raw.Stmt.GetCreateSeqStmt() != nil ||
			raw.Stmt.GetAlterSeqStmt() != nil ||
			raw.Stmt.GetCreateExtensionStmt() != nil ||
			raw.Stmt.GetCreateSchemaStmt() != nil ||
			raw.Stmt.GetGrantStmt() != nil ||
			raw.Stmt.GetAlterOwnerStmt() != nil {
			continue
		}

		s.warn("ignored non-CREATE-TABLE statement in Postgres DDL")
	}

	return s.finish()
}

func applyPGNumericTypmods(tn *pg_query.TypeName, rawType string, c *Column) {
	if tn == nil || c.Type != TypeFloat {
		return
	}
	if mods := tn.GetTypmods(); len(mods) > 0 {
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
}

func pgExtractCollation(cc *pg_query.CollateClause) string {
	if cc == nil {
		return ""
	}
	parts := pgStringNodes(cc.GetCollname())
	if len(parts) == 0 {
		return ""
	}
	return parts[len(parts)-1]
}

func pgNextval(n *pg_query.Node) bool {
	name := strings.Join(pgStringNodes(n.GetFuncCall().GetFuncname()), ".")
	return name == "nextval" || name == "pg_catalog.nextval"
}

func parsePostgresColumnDef(col *pg_query.ColumnDef, tableName string, s *ddlState) Column {
	rawType := pgTypeName(col.GetTypeName())
	c := Column{
		Name:      col.GetColname(),
		Type:      NormalizeSQLType(rawType),
		RawType:   rawType,
		Nullable:  !col.GetIsNotNull(),
		Collation: pgExtractCollation(col.GetCollClause()),
	}
	c.BitWidth, c.Precision, c.Scale = ParseNumericSpec(rawType)
	applyPGNumericTypmods(col.GetTypeName(), rawType, &c)
	upperRaw := strings.ToUpper(rawType)
	switch upperRaw {
	case "SERIAL", "BIGSERIAL", "SMALLSERIAL", "SERIAL2", "SERIAL4", "SERIAL8":
		c.Nullable = false
		s.add(Constraint{
			Kind:       ConstraintAutoInc,
			Table:      tableName,
			Columns:    []string{c.Name},
			StartValue: 1,
		})
	}
	var prev *ddlConstraint
	for _, cn := range col.GetConstraints() {
		con := cn.GetConstraint()
		if con == nil {
			continue
		}
		// Column attributes may include DEFERRABLE/INITIALLY DEFERRED
		// between the actual FK node and its NOT ENFORCED attribute.
		if con.GetContype() >= pg_query.ConstrType_CONSTR_ATTR_DEFERRABLE {
			if prev != nil && con.GetContype() == pg_query.ConstrType_CONSTR_ATTR_NOT_ENFORCED {
				prev.disabled = true
			}
			continue
		}
		prev = nil
		switch con.GetContype() {
		case pg_query.ConstrType_CONSTR_NULL:
			c.Nullable = true
		case pg_query.ConstrType_CONSTR_IDENTITY:
			c.Nullable = false
			s.add(Constraint{
				Kind:       ConstraintAutoInc,
				Name:       con.GetConname(),
				Table:      tableName,
				Columns:    []string{c.Name},
				StartValue: 1,
			})
		case pg_query.ConstrType_CONSTR_DEFAULT:
			if pgNextval(con.GetRawExpr()) {
				s.add(Constraint{Kind: ConstraintAutoInc, Table: tableName, Columns: []string{c.Name}, StartValue: 1})
			}
		default:
			prev = parsePostgresConstraint(con, tableName, c.Name, s)
		}
	}
	return c
}

func parsePostgresConstraint(con *pg_query.Constraint, tableName, column string, s *ddlState) *ddlConstraint {
	if con.GetWithoutOverlaps() || con.GetFkWithPeriod() || con.GetPkWithPeriod() {
		s.warn("ignored PostgreSQL 18 temporal WITHOUT OVERLAPS/PERIOD constraint %q on %s", con.GetConname(), tableName)
		return nil
	}
	c := Constraint{Table: tableName, Name: con.GetConname(), Columns: pgStringNodes(con.GetKeys())}
	if column != "" {
		c.Columns = []string{column}
	}
	switch con.GetContype() {
	case pg_query.ConstrType_CONSTR_NOTNULL:
		c.Kind = ConstraintNotNull
	case pg_query.ConstrType_CONSTR_PRIMARY, pg_query.ConstrType_CONSTR_UNIQUE:
		c.Kind = ConstraintUnique
		if con.GetContype() == pg_query.ConstrType_CONSTR_PRIMARY {
			c.Kind = ConstraintPrimaryKey
		}
		c.NullsNotDistinct = con.GetNullsNotDistinct()
		if con.GetIndexname() != "" {
			key := s.named(tableName, con.GetIndexname(), ConstraintUnique)
			if key != nil {
				key.Kind = c.Kind
				if c.Name != "" {
					key.Name = c.Name
				}
			}
			return key
		}
	case pg_query.ConstrType_CONSTR_FOREIGN:
		if ns := con.GetPktable().GetSchemaname(); ns != "" && ns != s.Namespace {
			s.warn("skipped foreign key %q on %s referencing a table outside the schema", c.Name, tableName)
			return nil
		}
		c.Kind = ConstraintForeignKey
		if column == "" {
			c.Columns = pgStringNodes(con.GetFkAttrs())
		}
		c.RefTable = con.GetPktable().GetRelname()
		c.RefColumns = pgStringNodes(con.GetPkAttrs())
	case pg_query.ConstrType_CONSTR_CHECK:
		c.Kind = ConstraintCheck
		c.Columns = nil
		var ok bool
		c.Check, ok = lowerPGCheckExpr(con.GetRawExpr())
		if !ok {
			s.warn("skipped unsupported CHECK constraint %q on %s", c.Name, tableName)
			return nil
		}
	default:
		return nil
	}
	key := s.add(c)
	if c.Kind == ConstraintCheck || c.Kind == ConstraintForeignKey {
		key.disabled = !con.GetIsEnforced()
	}
	key.unvalidated = con.GetSkipValidation() && !key.disabled
	return key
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
		case pg_query.A_Expr_Kind_AEXPR_IN, pg_query.A_Expr_Kind_AEXPR_OP_ANY, pg_query.A_Expr_Kind_AEXPR_OP_ALL:
			col, ok := pgColName(ae.GetLexpr())
			if !ok {
				return nil, false
			}
			items := ae.GetRexpr().GetList().GetItems()
			if ae.GetKind() != pg_query.A_Expr_Kind_AEXPR_IN {
				// pg_get_constraintdef rewrites IN to equality ANY and NOT IN to <> ALL.
				op := strings.Join(pgStringNodes(ae.GetName()), "")
				if ae.GetKind() == pg_query.A_Expr_Kind_AEXPR_OP_ANY && op != "=" ||
					ae.GetKind() == pg_query.A_Expr_Kind_AEXPR_OP_ALL && op != "<>" {
					return nil, false
				}
				items = ae.GetRexpr().GetAArrayExpr().GetElements()
			}
			if len(items) == 0 {
				return nil, false
			}
			var lits []CheckLiteral
			for _, item := range items {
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

func negateNumber(s string) string {
	if strings.HasPrefix(s, "-") {
		return s[1:]
	}
	return "-" + s
}

func pgCheckLit(n *pg_query.Node) (*CheckLiteral, bool) {
	if n == nil {
		return nil, false
	}
	if cast := n.GetTypeCast(); cast != nil {
		tn := cast.GetTypeName()
		if len(tn.GetTypmods()) != 0 || len(tn.GetArrayBounds()) != 0 {
			return nil, false
		}
		name := strings.Join(pgStringNodes(tn.GetNames()), ".")
		lit, ok := pgCheckLit(cast.GetArg())
		if ok && ((name == "text" || name == "pg_catalog.text") && lit.IsString ||
			(name == "numeric" || name == "pg_catalog.numeric") && lit.IsInt) {
			return lit, true
		}
		return nil, false
	}
	if ae := n.GetAExpr(); ae != nil && ae.GetLexpr() == nil {
		op := strings.Join(pgStringNodes(ae.GetName()), "")
		if op == "-" {
			lit, ok := pgCheckLit(ae.GetRexpr())
			if ok && lit.Exact != "" {
				lit.Exact = negateNumber(lit.Exact)
				return lit, true
			}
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
			return &CheckLiteral{IsFloat: true, Exact: fv.GetFval()}, true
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
