package schema

import (
	"context"
	"database/sql"
	"fmt"
	"sort"
	"strings"

	_ "github.com/go-sql-driver/mysql"
	_ "github.com/jackc/pgx/v5/stdlib"
	pg_query "github.com/pganalyze/pg_query_go/v18"
	"github.com/pingcap/tidb/pkg/parser"
	"github.com/pingcap/tidb/pkg/parser/ast"

	"eql/pkg/dialect"
)

// IntrospectDB connects to a live PostgreSQL 18 or MySQL 8.0 database and extracts
// a normalized Schema (tables, columns, types, collations, PK/UNIQUE/FK/CHECK constraints).
// When schemaName is empty, Postgres defaults to "public" and MySQL defaults to DATABASE().
func IntrospectDB(ctx context.Context, d dialect.Dialect, dsn, schemaName string) (*Schema, []string, error) {
	if !d.Valid() {
		return nil, nil, fmt.Errorf("invalid dialect %q", d)
	}
	driver := "pgx"
	if d == dialect.MySQL {
		driver = "mysql"
	}
	db, err := sql.Open(driver, dsn)
	if err != nil {
		return nil, nil, fmt.Errorf("open %s connection: %w", d, err)
	}
	defer db.Close()
	return IntrospectSQLDB(ctx, db, d, schemaName)
}

// IntrospectSQLDB extracts a normalized Schema from an existing *sql.DB connection.
func IntrospectSQLDB(ctx context.Context, db *sql.DB, d dialect.Dialect, schemaName string) (*Schema, []string, error) {
	switch d {
	case dialect.Postgres:
		return introspectPostgres(ctx, db, schemaName)
	case dialect.MySQL:
		return introspectMySQL(ctx, db, schemaName)
	default:
		return nil, nil, fmt.Errorf("unsupported dialect %q", d)
	}
}

func introspectPostgres(ctx context.Context, db *sql.DB, schemaName string) (*Schema, []string, error) {
	if schemaName == "" {
		schemaName = "public"
	}
	s := &Schema{}
	var warnings []string

	// 1. Tables & columns with formatted types, nullability, identity/serial, and collations.
	colRows, err := db.QueryContext(ctx, `
		SELECT
			c.relname AS table_name,
			a.attname AS column_name,
			pg_catalog.format_type(a.atttypid, a.atttypmod) AS formatted_type,
			NOT a.attnotnull AS is_nullable,
			COALESCE(coll.collname, '') AS collation_name,
			a.attidentity::text AS identity_kind,
			COALESCE(pg_get_expr(ad.adbin, ad.adrelid), '') AS default_expr
		FROM pg_catalog.pg_class c
		JOIN pg_catalog.pg_namespace n ON n.oid = c.relnamespace
		JOIN pg_catalog.pg_attribute a ON a.attrelid = c.oid
		LEFT JOIN pg_catalog.pg_collation coll ON coll.oid = a.attcollation AND a.attcollation <> 0
		LEFT JOIN pg_catalog.pg_attrdef ad ON ad.adrelid = a.attrelid AND ad.adnum = a.attnum
		WHERE n.nspname = $1
		  AND c.relkind IN ('r', 'p')
		  AND a.attnum > 0
		  AND NOT a.attisdropped
		ORDER BY c.relname, a.attnum
	`, schemaName)
	if err != nil {
		return nil, nil, fmt.Errorf("query pg_catalog columns: %w", err)
	}
	defer colRows.Close()

	tblIndex := make(map[string]int)
	for colRows.Next() {
		var tblName, colName, rawType, collName, identityKind, defExpr string
		var nullable bool
		if err := colRows.Scan(&tblName, &colName, &rawType, &nullable, &collName, &identityKind, &defExpr); err != nil {
			return nil, nil, fmt.Errorf("scan pg_catalog column: %w", err)
		}
		idx, ok := tblIndex[tblName]
		if !ok {
			idx = len(s.Tables)
			tblIndex[tblName] = idx
			s.Tables = append(s.Tables, Table{Name: tblName})
		}
		if collName == "default" {
			collName = ""
		}
		c := Column{
			Name:      colName,
			Type:      NormalizeSQLType(rawType),
			RawType:   rawType,
			Nullable:  nullable,
			Collation: collName,
		}
		c.BitWidth, c.Precision, c.Scale = ParseNumericSpec(rawType)
		s.Tables[idx].Columns = append(s.Tables[idx].Columns, c)

		if identityKind == "a" || identityKind == "d" || strings.HasPrefix(strings.ToLower(defExpr), "nextval(") {
			s.Constraints = append(s.Constraints, Constraint{
				Kind:       ConstraintAutoInc,
				Table:      tblName,
				Columns:    []string{colName},
				StartValue: 1,
			})
		}
	}
	if err := colRows.Err(); err != nil {
		return nil, nil, err
	}

	// 2. Constraints (PK, UNIQUE, FK, CHECK) from pg_constraint (enforced & validated only).
	conRows, err := db.QueryContext(ctx, `
		SELECT
			con.conname,
			con.contype::text,
			c.relname AS table_name,
			COALESCE(rc.relname, '') AS ref_table,
			COALESCE((
				SELECT string_agg(a.attname, ',' ORDER BY k.ord)
				FROM unnest(con.conkey) WITH ORDINALITY AS k(attnum, ord)
				JOIN pg_catalog.pg_attribute a ON a.attrelid = con.conrelid AND a.attnum = k.attnum
			), '') AS cols,
			COALESCE((
				SELECT string_agg(a.attname, ',' ORDER BY k.ord)
				FROM unnest(con.confkey) WITH ORDINALITY AS k(attnum, ord)
				JOIN pg_catalog.pg_attribute a ON a.attrelid = con.confrelid AND a.attnum = k.attnum
			), '') AS ref_cols,
			pg_catalog.pg_get_constraintdef(con.oid) AS condef,
			COALESCE(i.indnullsnotdistinct, false) AS nulls_not_distinct
		FROM pg_catalog.pg_constraint con
		JOIN pg_catalog.pg_class c ON c.oid = con.conrelid
		JOIN pg_catalog.pg_namespace n ON n.oid = c.relnamespace
		LEFT JOIN pg_catalog.pg_class rc ON rc.oid = con.confrelid
		LEFT JOIN pg_catalog.pg_index i ON i.indexrelid = con.conindid
		WHERE n.nspname = $1
		  AND con.convalidated
		  AND con.contype IN ('p', 'u', 'f', 'c')
		ORDER BY c.relname, con.conname
	`, schemaName)
	if err != nil {
		return nil, nil, fmt.Errorf("query pg_constraint: %w", err)
	}
	defer conRows.Close()

	for conRows.Next() {
		var name, contype, tblName, refTable, colsCSV, refColsCSV, condef string
		var nullsNotDistinct bool
		if err := conRows.Scan(&name, &contype, &tblName, &refTable, &colsCSV, &refColsCSV, &condef, &nullsNotDistinct); err != nil {
			return nil, nil, fmt.Errorf("scan pg_constraint: %w", err)
		}
		if _, ok := tblIndex[tblName]; !ok {
			continue
		}
		cols := splitCSV(colsCSV)
		refCols := splitCSV(refColsCSV)
		switch contype {
		case "p":
			if len(cols) > 0 {
				s.Constraints = append(s.Constraints, Constraint{
					Kind:    ConstraintPrimaryKey,
					Name:    name,
					Table:   tblName,
					Columns: cols,
				})
			}
		case "u":
			if len(cols) > 0 {
				s.Constraints = append(s.Constraints, Constraint{
					Kind:             ConstraintUnique,
					Name:             name,
					Table:            tblName,
					Columns:          cols,
					NullsNotDistinct: nullsNotDistinct,
				})
			}
		case "f":
			if _, ok := tblIndex[refTable]; ok && len(cols) > 0 && len(cols) == len(refCols) {
				s.Constraints = append(s.Constraints, Constraint{
					Kind:       ConstraintForeignKey,
					Name:       name,
					Table:      tblName,
					Columns:    cols,
					RefTable:   refTable,
					RefColumns: refCols,
				})
			}
		case "c":
			if ce, ok := parsePGCheckDef(condef); ok {
				s.Constraints = append(s.Constraints, Constraint{
					Kind:  ConstraintCheck,
					Name:  name,
					Table: tblName,
					Check: ce,
				})
			} else {
				warnings = append(warnings, fmt.Sprintf("skipped unsupported CHECK constraint %q on %s: %s", name, tblName, condef))
			}
		}
	}
	if err := conRows.Err(); err != nil {
		return nil, nil, err
	}

	// 3. Standalone non-partial UNIQUE indexes not already backed by a pg_constraint.
	idxRows, err := db.QueryContext(ctx, `
		SELECT
			ic.relname AS index_name,
			tc.relname AS table_name,
			i.indnullsnotdistinct,
			string_agg(a.attname, ',' ORDER BY k.ord) AS cols
		FROM pg_catalog.pg_index i
		JOIN pg_catalog.pg_class tc ON tc.oid = i.indrelid
		JOIN pg_catalog.pg_class ic ON ic.oid = i.indexrelid
		JOIN pg_catalog.pg_namespace n ON n.oid = tc.relnamespace
		JOIN unnest(i.indkey::int2[]) WITH ORDINALITY AS k(attnum, ord) ON k.ord <= i.indnkeyatts
		JOIN pg_catalog.pg_attribute a ON a.attrelid = tc.oid AND a.attnum = k.attnum
		WHERE n.nspname = $1
		  AND i.indisunique
		  AND NOT i.indisprimary
		  AND i.indpred IS NULL
		  AND i.indexprs IS NULL
		  AND NOT EXISTS (SELECT 1 FROM pg_catalog.pg_constraint con WHERE con.conindid = i.indexrelid)
		GROUP BY ic.relname, tc.relname, i.indnullsnotdistinct
		ORDER BY tc.relname, ic.relname
	`, schemaName)
	if err == nil {
		defer idxRows.Close()
		for idxRows.Next() {
			var idxName, tblName, colsCSV string
			var nullsNotDistinct bool
			if err := idxRows.Scan(&idxName, &tblName, &nullsNotDistinct, &colsCSV); err == nil {
				cols := splitCSV(colsCSV)
				if _, ok := tblIndex[tblName]; ok && len(cols) > 0 {
					s.Constraints = append(s.Constraints, Constraint{
						Kind:             ConstraintUnique,
						Name:             idxName,
						Table:            tblName,
						Columns:          cols,
						NullsNotDistinct: nullsNotDistinct,
					})
				}
			}
		}
	}

	if err := s.Normalize(); err != nil {
		return nil, warnings, err
	}
	return s, warnings, nil
}

func introspectMySQL(ctx context.Context, db *sql.DB, schemaName string) (*Schema, []string, error) {
	if schemaName == "" {
		if err := db.QueryRowContext(ctx, "SELECT DATABASE()").Scan(&schemaName); err != nil || schemaName == "" {
			return nil, nil, fmt.Errorf("could not determine active MySQL database (pass --db-schema)")
		}
	}
	s := &Schema{}
	var warnings []string

	// 1. Columns (including COLUMN_TYPE, IS_NULLABLE, COLLATION_NAME, EXTRA).
	colRows, err := db.QueryContext(ctx, `
		SELECT
			c.TABLE_NAME,
			c.COLUMN_NAME,
			c.COLUMN_TYPE,
			c.IS_NULLABLE,
			COALESCE(c.COLLATION_NAME, ''),
			COALESCE(c.EXTRA, '')
		FROM information_schema.COLUMNS c
		JOIN information_schema.TABLES t
		  ON t.TABLE_SCHEMA = c.TABLE_SCHEMA AND t.TABLE_NAME = c.TABLE_NAME
		WHERE c.TABLE_SCHEMA = ?
		  AND t.TABLE_TYPE = 'BASE TABLE'
		ORDER BY c.TABLE_NAME, c.ORDINAL_POSITION
	`, schemaName)
	if err != nil {
		return nil, nil, fmt.Errorf("query information_schema.COLUMNS: %w", err)
	}
	defer colRows.Close()

	tblIndex := make(map[string]int)
	for colRows.Next() {
		var tblName, colName, rawType, isNullStr, collName, extra string
		if err := colRows.Scan(&tblName, &colName, &rawType, &isNullStr, &collName, &extra); err != nil {
			return nil, nil, fmt.Errorf("scan MySQL column: %w", err)
		}
		idx, ok := tblIndex[tblName]
		if !ok {
			idx = len(s.Tables)
			tblIndex[tblName] = idx
			s.Tables = append(s.Tables, Table{Name: tblName})
		}
		c := Column{
			Name:      colName,
			Type:      NormalizeSQLType(rawType),
			RawType:   rawType,
			Nullable:  strings.EqualFold(isNullStr, "YES"),
			Collation: collName,
		}
		if c.Type == TypeInt || c.Type == TypeFloat {
			u := strings.ToUpper(rawType)
			c.Unsigned = strings.HasSuffix(u, " UNSIGNED") || strings.HasSuffix(u, " ZEROFILL")
		}
		c.BitWidth, c.Precision, c.Scale = ParseNumericSpec(rawType)
		s.Tables[idx].Columns = append(s.Tables[idx].Columns, c)

		if strings.Contains(strings.ToLower(extra), "auto_increment") {
			s.Constraints = append(s.Constraints, Constraint{
				Kind:       ConstraintAutoInc,
				Table:      tblName,
				Columns:    []string{colName},
				StartValue: 1,
			})
		}
	}
	if err := colRows.Err(); err != nil {
		return nil, nil, err
	}

	// 2. PK, UNIQUE, and FK constraints from KEY_COLUMN_USAGE + TABLE_CONSTRAINTS.
	type conKey struct {
		table string
		name  string
	}
	type conAccum struct {
		kind     string
		refTable string
		cols     []string
		refCols  []string
	}
	acc := make(map[conKey]*conAccum)
	var accOrder []conKey

	kcuRows, err := db.QueryContext(ctx, `
		SELECT
			tc.TABLE_NAME,
			tc.CONSTRAINT_NAME,
			tc.CONSTRAINT_TYPE,
			kcu.COLUMN_NAME,
			COALESCE(kcu.REFERENCED_TABLE_NAME, ''),
			COALESCE(kcu.REFERENCED_COLUMN_NAME, '')
		FROM information_schema.TABLE_CONSTRAINTS tc
		JOIN information_schema.KEY_COLUMN_USAGE kcu
		  ON tc.CONSTRAINT_SCHEMA = kcu.CONSTRAINT_SCHEMA
		 AND tc.TABLE_NAME = kcu.TABLE_NAME
		 AND tc.CONSTRAINT_NAME = kcu.CONSTRAINT_NAME
		WHERE tc.CONSTRAINT_SCHEMA = ?
		  AND tc.CONSTRAINT_TYPE IN ('PRIMARY KEY', 'UNIQUE', 'FOREIGN KEY')
		ORDER BY tc.TABLE_NAME, tc.CONSTRAINT_NAME, kcu.ORDINAL_POSITION
	`, schemaName)
	if err != nil {
		return nil, nil, fmt.Errorf("query MySQL key constraints: %w", err)
	}
	defer kcuRows.Close()

	for kcuRows.Next() {
		var tblName, conName, conType, colName, refTbl, refCol string
		if err := kcuRows.Scan(&tblName, &conName, &conType, &colName, &refTbl, &refCol); err != nil {
			return nil, nil, fmt.Errorf("scan MySQL constraint: %w", err)
		}
		if _, ok := tblIndex[tblName]; !ok {
			continue
		}
		k := conKey{table: tblName, name: conName}
		a, exists := acc[k]
		if !exists {
			a = &conAccum{kind: conType, refTable: refTbl}
			acc[k] = a
			accOrder = append(accOrder, k)
		}
		a.cols = append(a.cols, colName)
		if refCol != "" {
			a.refCols = append(a.refCols, refCol)
		}
	}
	if err := kcuRows.Err(); err != nil {
		return nil, nil, err
	}

	sort.Slice(accOrder, func(i, j int) bool {
		if accOrder[i].table != accOrder[j].table {
			return accOrder[i].table < accOrder[j].table
		}
		return accOrder[i].name < accOrder[j].name
	})
	for _, k := range accOrder {
		a := acc[k]
		switch a.kind {
		case "PRIMARY KEY":
			s.Constraints = append(s.Constraints, Constraint{
				Kind:    ConstraintPrimaryKey,
				Name:    k.name,
				Table:   k.table,
				Columns: a.cols,
			})
		case "UNIQUE":
			s.Constraints = append(s.Constraints, Constraint{
				Kind:    ConstraintUnique,
				Name:    k.name,
				Table:   k.table,
				Columns: a.cols,
			})
		case "FOREIGN KEY":
			if _, ok := tblIndex[a.refTable]; ok && len(a.cols) == len(a.refCols) && len(a.cols) > 0 {
				s.Constraints = append(s.Constraints, Constraint{
					Kind:       ConstraintForeignKey,
					Name:       k.name,
					Table:      k.table,
					Columns:    a.cols,
					RefTable:   a.refTable,
					RefColumns: a.refCols,
				})
			}
		}
	}

	// 3. CHECK constraints (MySQL 8.0.16+).
	chkRows, err := db.QueryContext(ctx, `
		SELECT tc.TABLE_NAME, tc.CONSTRAINT_NAME, cc.CHECK_CLAUSE
		FROM information_schema.TABLE_CONSTRAINTS tc
		JOIN information_schema.CHECK_CONSTRAINTS cc
		  ON tc.CONSTRAINT_SCHEMA = cc.CONSTRAINT_SCHEMA
		 AND tc.CONSTRAINT_NAME = cc.CONSTRAINT_NAME
		WHERE tc.CONSTRAINT_SCHEMA = ?
		  AND tc.CONSTRAINT_TYPE = 'CHECK'
		  AND tc.ENFORCED = 'YES'
		ORDER BY tc.TABLE_NAME, tc.CONSTRAINT_NAME
	`, schemaName)
	if err == nil {
		defer chkRows.Close()
		for chkRows.Next() {
			var tblName, conName, clause string
			if err := chkRows.Scan(&tblName, &conName, &clause); err != nil {
				continue
			}
			if _, ok := tblIndex[tblName]; !ok {
				continue
			}
			if ce, ok := parseMySQLCheckDef(clause); ok {
				s.Constraints = append(s.Constraints, Constraint{
					Kind:  ConstraintCheck,
					Name:  conName,
					Table: tblName,
					Check: ce,
				})
			} else {
				warnings = append(warnings, fmt.Sprintf("skipped unsupported MySQL CHECK constraint %q on %s: %s", conName, tblName, clause))
			}
		}
	}

	if err := s.Normalize(); err != nil {
		return nil, warnings, err
	}
	return s, warnings, nil
}

func parsePGCheckDef(condef string) (*CheckExpr, bool) {
	// pg_get_constraintdef returns e.g. "CHECK ((salary >= 0))".
	res, err := pg_query.Parse("CREATE TABLE _t (_c INT "+condef+")", pg_query.ParseDefault)
	if err != nil || len(res.Stmts) == 0 {
		return nil, false
	}
	cs := res.Stmts[0].GetStmt().GetCreateStmt()
	if cs == nil || len(cs.GetTableElts()) == 0 {
		return nil, false
	}
	if col := cs.GetTableElts()[0].GetColumnDef(); col != nil {
		for _, cn := range col.GetConstraints() {
			if con := cn.GetConstraint(); con != nil && con.GetContype() == pg_query.ConstrType_CONSTR_CHECK {
				return lowerPGCheckExpr(con.GetRawExpr())
			}
		}
	}
	return nil, false
}

func parseMySQLCheckDef(clause string) (*CheckExpr, bool) {
	p := parser.New()
	stmts, _, err := p.Parse("SELECT 1 FROM _t WHERE "+clause, "", "")
	if err != nil || len(stmts) == 0 {
		return nil, false
	}
	sel, ok := stmts[0].(*ast.SelectStmt)
	if !ok || sel.Where == nil {
		return nil, false
	}
	return lowerMySQLCheckExpr(sel.Where)
}

func splitCSV(s string) []string {
	if strings.TrimSpace(s) == "" {
		return nil
	}
	parts := strings.Split(s, ",")
	out := make([]string, 0, len(parts))
	for _, p := range parts {
		if t := strings.TrimSpace(p); t != "" {
			out = append(out, t)
		}
	}
	return out
}
