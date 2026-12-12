package schema

import (
	"context"
	"database/sql"
	"encoding/json"
	"fmt"
	"regexp"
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
	if !d.Valid() {
		return nil, nil, fmt.Errorf("unsupported dialect %q", d)
	}
	// Keep all catalog reads on one connection and transaction. MySQL's
	// information_schema can still reflect concurrent DDL.
	tx, err := db.BeginTx(ctx, &sql.TxOptions{Isolation: sql.LevelRepeatableRead, ReadOnly: true})
	if err != nil {
		return nil, nil, fmt.Errorf("begin schema introspection: %w", err)
	}
	defer tx.Rollback()
	if d == dialect.Postgres {
		return introspectPostgres(ctx, tx, schemaName)
	}
	return introspectMySQL(ctx, tx, schemaName)
}

func introspectPostgres(ctx context.Context, db *sql.Tx, schemaName string) (*Schema, []string, error) {
	if schemaName == "" {
		schemaName = "public"
	}
	s := &Schema{Dialect: dialect.Postgres, Namespace: schemaName}
	var warnings []string

	// 1. Tables & columns with formatted types, nullability, identity/serial, and collations.
	colRows, err := db.QueryContext(ctx, `
		SELECT
			c.relname AS table_name,
			a.attname AS column_name,
			pg_catalog.format_type(a.atttypid, a.atttypmod) AS formatted_type,
			NOT a.attnotnull OR EXISTS (
				SELECT 1 FROM pg_catalog.pg_constraint nn
				WHERE nn.conrelid = c.oid AND nn.contype = 'n'
				  AND a.attnum = ANY(nn.conkey) AND NOT (nn.convalidated AND nn.conenforced)
			) AS is_nullable,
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
			COALESCE(rc.relnamespace = n.oid, false) AS local_ref,
			con.convalidated AND con.conenforced AND NOT con.conperiod AS usable,
			COALESCE((
				SELECT json_agg(a.attname ORDER BY k.ord)
				FROM unnest(con.conkey) WITH ORDINALITY AS k(attnum, ord)
				JOIN pg_catalog.pg_attribute a ON a.attrelid = con.conrelid AND a.attnum = k.attnum
			), '[]') AS cols,
			COALESCE((
				SELECT json_agg(a.attname ORDER BY k.ord)
				FROM unnest(con.confkey) WITH ORDINALITY AS k(attnum, ord)
				JOIN pg_catalog.pg_attribute a ON a.attrelid = con.confrelid AND a.attnum = k.attnum
			), '[]') AS ref_cols,
			pg_catalog.pg_get_constraintdef(con.oid) AS condef,
			COALESCE(i.indnullsnotdistinct, false) AS nulls_not_distinct
		FROM pg_catalog.pg_constraint con
		JOIN pg_catalog.pg_class c ON c.oid = con.conrelid
		JOIN pg_catalog.pg_namespace n ON n.oid = c.relnamespace
		LEFT JOIN pg_catalog.pg_class rc ON rc.oid = con.confrelid
		LEFT JOIN pg_catalog.pg_index i ON i.indexrelid = con.conindid
		WHERE n.nspname = $1
		  AND con.contype IN ('p', 'u', 'f', 'c', 'n')
		ORDER BY c.relname, con.conname
	`, schemaName)
	if err != nil {
		return nil, nil, fmt.Errorf("query pg_constraint: %w", err)
	}
	defer conRows.Close()

	for conRows.Next() {
		var name, contype, tblName, refTable, condef string
		var colsJSON, refColsJSON []byte
		var localRef, usable, nullsNotDistinct bool
		if err := conRows.Scan(&name, &contype, &tblName, &refTable, &localRef, &usable, &colsJSON, &refColsJSON, &condef, &nullsNotDistinct); err != nil {
			return nil, nil, fmt.Errorf("scan pg_constraint: %w", err)
		}
		if _, ok := tblIndex[tblName]; !ok {
			continue
		}
		if !usable {
			warnings = append(warnings, fmt.Sprintf("skipped NOT VALID, NOT ENFORCED or temporal constraint %q on %s", name, tblName))
			continue
		}
		var cols, refCols []string
		if err := json.Unmarshal(colsJSON, &cols); err != nil {
			return nil, warnings, fmt.Errorf("decode columns of %q: %w", name, err)
		}
		if err := json.Unmarshal(refColsJSON, &refCols); err != nil {
			return nil, warnings, fmt.Errorf("decode referenced columns of %q: %w", name, err)
		}
		switch contype {
		case "n":
			s.Constraints = append(s.Constraints, Constraint{Kind: ConstraintNotNull, Name: name, Table: tblName, Columns: cols})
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
			if _, ok := tblIndex[refTable]; !localRef || !ok {
				warnings = append(warnings, fmt.Sprintf("skipped foreign key %q on %s referencing a table outside the schema", name, tblName))
			} else {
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
			json_agg(a.attname ORDER BY k.ord) AS cols,
			i.indisvalid AND i.indisready AND i.indislive AND i.indpred IS NULL
				AND i.indexprs IS NULL AND bool_and(op.opcdefault AND i.indcollation[k.ord-1] = a.attcollation) AS usable
		FROM pg_catalog.pg_index i
		JOIN pg_catalog.pg_class tc ON tc.oid = i.indrelid
		JOIN pg_catalog.pg_class ic ON ic.oid = i.indexrelid
		JOIN pg_catalog.pg_namespace n ON n.oid = tc.relnamespace
		JOIN unnest(i.indkey::int2[]) WITH ORDINALITY AS k(attnum, ord) ON k.ord <= i.indnkeyatts
		LEFT JOIN pg_catalog.pg_attribute a ON a.attrelid = tc.oid AND a.attnum = k.attnum
		JOIN pg_catalog.pg_opclass op ON op.oid = i.indclass[k.ord-1]
		WHERE n.nspname = $1
		  AND i.indisunique
		  AND NOT i.indisprimary
		  AND NOT EXISTS (SELECT 1 FROM pg_catalog.pg_constraint con
		                  WHERE con.conindid = i.indexrelid AND con.contype IN ('p','u','x'))
		GROUP BY ic.relname, tc.relname, i.indnullsnotdistinct, i.indisvalid, i.indisready,
		         i.indislive, (i.indpred IS NULL), (i.indexprs IS NULL)
		ORDER BY tc.relname, ic.relname
	`, schemaName)
	if err != nil {
		return nil, warnings, fmt.Errorf("query pg_index: %w", err)
	}
	defer idxRows.Close()
	for idxRows.Next() {
		var con Constraint
		var cols []byte
		var usable bool
		if err := idxRows.Scan(&con.Name, &con.Table, &con.NullsNotDistinct, &cols, &usable); err != nil {
			return nil, warnings, fmt.Errorf("scan pg_index: %w", err)
		}
		if _, ok := tblIndex[con.Table]; !ok {
			continue
		}
		if !usable {
			warnings = append(warnings, fmt.Sprintf("skipped unsupported or invalid unique index %q on %s", con.Name, con.Table))
			continue
		}
		if err := json.Unmarshal(cols, &con.Columns); err != nil {
			return nil, warnings, fmt.Errorf("decode index %q: %w", con.Name, err)
		}
		con.Kind = ConstraintUnique
		s.Constraints = append(s.Constraints, con)
	}
	if err := idxRows.Err(); err != nil {
		return nil, warnings, fmt.Errorf("read pg_index: %w", err)
	}

	if err := s.Normalize(); err != nil {
		return nil, warnings, err
	}
	return s, warnings, nil
}

func introspectMySQL(ctx context.Context, db *sql.Tx, schemaName string) (*Schema, []string, error) {
	if schemaName == "" {
		if err := db.QueryRowContext(ctx, "SELECT COALESCE(DATABASE(), '')").Scan(&schemaName); err != nil {
			return nil, nil, fmt.Errorf("query active MySQL database: %w", err)
		}
		if schemaName == "" {
			return nil, nil, fmt.Errorf("could not determine active MySQL database (pass --db-schema)")
		}
	}
	s := &Schema{Dialect: dialect.MySQL, Namespace: schemaName}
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

	// KEY_COLUMN_USAGE omits functional key parts. Read every unique key part
	// from STATISTICS and reject the entire key if any part isn't a plain column.
	kcuRows, err := db.QueryContext(ctx, `
		SELECT TABLE_NAME, INDEX_NAME AS key_name, SEQ_IN_INDEX AS pos,
		       IF(INDEX_NAME = 'PRIMARY', 'primary_key', 'unique') AS kind,
		       COALESCE(COLUMN_NAME, ''), COLUMN_NAME IS NOT NULL AND SUB_PART IS NULL,
		       '', ''
		FROM information_schema.STATISTICS
		WHERE TABLE_SCHEMA = ? AND NON_UNIQUE = 0
		UNION ALL
		SELECT TABLE_NAME, CONSTRAINT_NAME, ORDINAL_POSITION, 'foreign_key',
		       COLUMN_NAME, REFERENCED_TABLE_SCHEMA = TABLE_SCHEMA,
		       REFERENCED_TABLE_NAME, REFERENCED_COLUMN_NAME
		FROM information_schema.KEY_COLUMN_USAGE
		WHERE TABLE_SCHEMA = ? AND REFERENCED_TABLE_NAME IS NOT NULL
		ORDER BY TABLE_NAME, key_name, kind, pos
	`, schemaName, schemaName)
	if err != nil {
		return nil, nil, fmt.Errorf("query MySQL key constraints: %w", err)
	}
	defer kcuRows.Close()

	var key Constraint
	var skipped bool
	finishKey := func() {
		if key.Table == "" {
			return
		}
		if _, ok := tblIndex[key.Table]; !ok {
			return
		}
		if _, ok := tblIndex[key.RefTable]; key.Kind == ConstraintForeignKey && (!ok || skipped) {
			warnings = append(warnings, fmt.Sprintf("skipped foreign key %q on %s referencing a table outside the schema", key.Name, key.Table))
		} else if skipped {
			warnings = append(warnings, fmt.Sprintf("skipped expression or prefix key %q on %s", key.Name, key.Table))
		} else {
			s.Constraints = append(s.Constraints, key)
		}
	}
	for kcuRows.Next() {
		var part Constraint
		var pos int
		var colName, refCol string
		var usable bool
		if err := kcuRows.Scan(&part.Table, &part.Name, &pos, &part.Kind, &colName, &usable, &part.RefTable, &refCol); err != nil {
			return nil, nil, fmt.Errorf("scan MySQL constraint: %w", err)
		}
		if part.Table != key.Table || part.Name != key.Name || part.Kind != key.Kind {
			finishKey()
			key, skipped = part, false
		}
		skipped = skipped || !usable || pos != len(key.Columns)+1
		key.Columns = append(key.Columns, colName)
		if refCol != "" {
			key.RefColumns = append(key.RefColumns, refCol)
		}
	}
	if err := kcuRows.Err(); err != nil {
		return nil, nil, err
	}
	finishKey()

	// 3. CHECK constraints (MySQL 8.0.16+).
	chkRows, err := db.QueryContext(ctx, `
		SELECT tc.TABLE_NAME, tc.CONSTRAINT_NAME, cc.CHECK_CLAUSE, tc.ENFORCED
		FROM information_schema.TABLE_CONSTRAINTS tc
		JOIN information_schema.CHECK_CONSTRAINTS cc
		  ON tc.CONSTRAINT_SCHEMA = cc.CONSTRAINT_SCHEMA
		 AND tc.CONSTRAINT_NAME = cc.CONSTRAINT_NAME
		WHERE tc.CONSTRAINT_SCHEMA = ?
		  AND tc.CONSTRAINT_TYPE = 'CHECK'
		ORDER BY tc.TABLE_NAME, tc.CONSTRAINT_NAME
	`, schemaName)
	if err != nil {
		return nil, warnings, fmt.Errorf("query MySQL CHECK constraints: %w", err)
	}
	defer chkRows.Close()
	for chkRows.Next() {
		var tblName, conName, clause, enforced string
		if err := chkRows.Scan(&tblName, &conName, &clause, &enforced); err != nil {
			return nil, warnings, fmt.Errorf("scan MySQL CHECK: %w", err)
		}
		if _, ok := tblIndex[tblName]; !ok {
			continue
		}
		if enforced != "YES" {
			warnings = append(warnings, fmt.Sprintf("skipped NOT ENFORCED CHECK %q on %s", conName, tblName))
		} else if ce, ok := parseMySQLCheckDef(clause); ok {
			s.Constraints = append(s.Constraints, Constraint{Kind: ConstraintCheck, Name: conName, Table: tblName, Check: ce})
		} else {
			warnings = append(warnings, fmt.Sprintf("skipped unsupported MySQL CHECK constraint %q on %s: %s", conName, tblName, clause))
		}
	}
	if err := chkRows.Err(); err != nil {
		return nil, warnings, fmt.Errorf("read MySQL CHECK constraints: %w", err)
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

var mysqlCatalogText = regexp.MustCompile(`(?i)_utf8mb4\\'([^'\\]*)\\'`)

func parseMySQLCheckDef(clause string) (*CheckExpr, bool) {
	// MySQL 8.0 escapes the delimiters of charset-prefixed literals in
	// CHECK_CLAUSE. Only undo this for simple, unambiguous literal bodies.
	if strings.Contains(clause, `\'`) {
		rest := mysqlCatalogText.ReplaceAllString(clause, "")
		if strings.ContainsAny(rest, `'\`) {
			return nil, false
		}
		clause = mysqlCatalogText.ReplaceAllString(clause, "'$1'")
	}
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
