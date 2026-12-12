package validator

import (
	"context"
	"crypto/rand"
	"database/sql"
	"encoding/hex"
	"fmt"
	"slices"
	"sort"
	"strconv"
	"strings"
	"time"

	_ "github.com/go-sql-driver/mysql"
	_ "github.com/jackc/pgx/v5/stdlib"

	"eql/pkg/dialect"
	"eql/pkg/schema"
	"eql/pkg/smt"
)

// Outcome describes the ground-truth result of executing Q1 and Q2 on a concrete database.
type Outcome struct {
	Confirmed  bool    `json:"confirmed"`
	Q1Rows     [][]any `json:"q1_rows,omitempty"`
	Q2Rows     [][]any `json:"q2_rows,omitempty"`
	Q1Err      string  `json:"q1_err,omitempty"`
	Q2Err      string  `json:"q2_err,omitempty"`
	DiffReason string  `json:"diff_reason,omitempty"`
}

// Validator validates a candidate counterexample database against a live SQL engine.
type Validator interface {
	Validate(
		ctx context.Context,
		d dialect.Dialect,
		ddl string,
		s *schema.Schema,
		q1, q2 string,
		tables []smt.CounterexampleTable,
		listSemantics bool,
	) (Outcome, error)
}

// SQLValidator validates counterexamples on a live PostgreSQL 18 or MySQL 8.0 database
// using transaction-rolled-back temporary schemas (Postgres) or ephemeral isolated databases (MySQL).
type SQLValidator struct {
	DSN string
}

// NewSQLValidator creates a live DB validator for the given connection DSN.
func NewSQLValidator(dsn string) *SQLValidator {
	return &SQLValidator{DSN: dsn}
}

func (v *SQLValidator) Validate(
	ctx context.Context,
	d dialect.Dialect,
	ddl string,
	s *schema.Schema,
	q1, q2 string,
	tables []smt.CounterexampleTable,
	listSemantics bool,
) (Outcome, error) {
	driver := "pgx"
	if d == dialect.MySQL {
		driver = "mysql"
	}
	db, err := sql.Open(driver, v.DSN)
	if err != nil {
		return Outcome{}, fmt.Errorf("open %s connection: %w", d, err)
	}
	defer db.Close()

	return ValidateOnDB(ctx, db, d, ddl, s, q1, q2, tables, listSemantics)
}

// ValidateOnDB runs isolated counterexample validation against an existing *sql.DB.
func ValidateOnDB(
	ctx context.Context,
	db *sql.DB,
	d dialect.Dialect,
	ddl string,
	s *schema.Schema,
	q1, q2 string,
	tables []smt.CounterexampleTable,
	listSemantics bool,
) (Outcome, error) {
	if ddl == "" && s != nil {
		ddl = SynthesizeDDL(d, s)
	}

	if d == dialect.Postgres {
		return validatePostgres(ctx, db, ddl, s, q1, q2, tables, listSemantics)
	}
	return validateMySQL(ctx, db, ddl, s, q1, q2, tables, listSemantics)
}

func validatePostgres(
	ctx context.Context,
	db *sql.DB,
	ddl string,
	s *schema.Schema,
	q1, q2 string,
	tables []smt.CounterexampleTable,
	listSemantics bool,
) (Outcome, error) {
	tx, err := db.BeginTx(ctx, nil)
	if err != nil {
		return Outcome{}, fmt.Errorf("begin postgres tx: %w", err)
	}
	defer tx.Rollback()

	tmpSchema := "eql_tmp_" + randHex(6)
	if _, err := tx.ExecContext(ctx, fmt.Sprintf("CREATE SCHEMA %s", tmpSchema)); err != nil {
		return Outcome{}, fmt.Errorf("create temp schema: %w", err)
	}
	if _, err := tx.ExecContext(ctx, fmt.Sprintf("SET LOCAL search_path TO %s", tmpSchema)); err != nil {
		return Outcome{}, fmt.Errorf("set search_path: %w", err)
	}
	if _, err := tx.ExecContext(ctx, ddl); err != nil {
		return Outcome{}, fmt.Errorf("apply DDL in temp schema: %w", err)
	}

	// Insert counterexample rows in FK-safe topological order.
	ordered := OrderTablesForInsert(tables, s)
	for _, tbl := range ordered {
		for _, ins := range BuildInsertStatements(dialect.Postgres, tbl) {
			if _, err := tx.ExecContext(ctx, ins); err != nil {
				// Counterexample violates an unmodeled DB constraint (e.g. complex CHECK/trigger) -> spurious!
				return Outcome{
					Confirmed:  false,
					DiffReason: fmt.Sprintf("counterexample rejected by database constraint during INSERT into %s: %v", tbl.Table, err),
				}, nil
			}
		}
	}

	// Run Q1 and Q2 inside savepoints so a runtime error (e.g. INT4 overflow / div-by-0) in one does not abort the tx.
	q1Rows, q1Err := queryWithSavepoint(ctx, tx, "sp_q1", q1)
	q2Rows, q2Err := queryWithSavepoint(ctx, tx, "sp_q2", q2)

	return CompareOutcomes(q1Rows, q1Err, q2Rows, q2Err, listSemantics), nil
}

func validateMySQL(
	ctx context.Context,
	db *sql.DB,
	ddl string,
	s *schema.Schema,
	q1, q2 string,
	tables []smt.CounterexampleTable,
	listSemantics bool,
) (Outcome, error) {
	conn, err := db.Conn(ctx)
	if err != nil {
		return Outcome{}, fmt.Errorf("acquire mysql conn: %w", err)
	}
	defer conn.Close()

	// Use an ephemeral isolated database rather than CREATE TEMPORARY TABLE so that:
	// 1. Self-referencing queries do not fail with MySQL Error 1137 ("Can't reopen table").
	// 2. FOREIGN KEY constraints and ALTER TABLE DDL statements are fully enforced.
	tmpDB := "eql_tmp_" + randHex(6)
	if _, err := conn.ExecContext(ctx, fmt.Sprintf("CREATE DATABASE `%s`", tmpDB)); err != nil {
		return Outcome{}, fmt.Errorf("create MySQL ephemeral database %s: %w", tmpDB, err)
	}
	defer func() {
		dropCtx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
		defer cancel()
		_, _ = conn.ExecContext(dropCtx, fmt.Sprintf("DROP DATABASE IF EXISTS `%s`", tmpDB))
	}()

	if _, err := conn.ExecContext(ctx, fmt.Sprintf("USE `%s`", tmpDB)); err != nil {
		return Outcome{}, fmt.Errorf("use MySQL ephemeral database %s: %w", tmpDB, err)
	}

	for _, stmt := range splitSQLStatements(ddl) {
		if _, err := conn.ExecContext(ctx, stmt); err != nil {
			return Outcome{}, fmt.Errorf("apply MySQL DDL in ephemeral DB: %w", err)
		}
	}

	ordered := OrderTablesForInsert(tables, s)
	for _, tbl := range ordered {
		for _, ins := range BuildInsertStatements(dialect.MySQL, tbl) {
			if _, err := conn.ExecContext(ctx, ins); err != nil {
				return Outcome{
					Confirmed:  false,
					DiffReason: fmt.Sprintf("counterexample rejected by MySQL constraint on %s: %v", tbl.Table, err),
				}, nil
			}
		}
	}

	q1Rows, q1Err := execSelect(ctx, conn, q1)
	q2Rows, q2Err := execSelect(ctx, conn, q2)
	return CompareOutcomes(q1Rows, q1Err, q2Rows, q2Err, listSemantics), nil
}

// Minimize performs 1-minimal delta-debugging on a confirmed counterexample by
// iteratively dropping rows while preserving live-DB refutation.
func Minimize(
	ctx context.Context,
	v Validator,
	d dialect.Dialect,
	ddl string,
	s *schema.Schema,
	q1, q2 string,
	ce *smt.Counterexample,
	listSemantics bool,
) (*smt.Counterexample, bool, error) {
	if ce == nil || v == nil {
		return ce, false, nil
	}
	cur := cloneTables(ce.Tables)
	changed := false
	improved := true
	for improved {
		improved = false
		for ti := range cur {
			for ri := len(cur[ti].Rows) - 1; ri >= 0; ri-- {
				cand := cloneTables(cur)
				cand[ti].Rows = append(cand[ti].Rows[:ri], cand[ti].Rows[ri+1:]...)
				out, err := v.Validate(ctx, d, ddl, s, q1, q2, cand, listSemantics)
				if err != nil {
					return ce, changed, err
				}
				if out.Confirmed {
					cur = cand
					changed = true
					improved = true
					break
				}
			}
		}
	}
	if !changed {
		return ce, false, nil
	}
	// Re-run once on the final minimized tables to capture exact outputs & diff summary.
	finalOut, err := v.Validate(ctx, d, ddl, s, q1, q2, cur, listSemantics)
	if err != nil {
		return ce, changed, err
	}
	outCE := *ce
	outCE.Tables = cur
	outCE.Q1Result = smt.QueryOutput{Columns: ce.Q1Result.Columns, Rows: finalOut.Q1Rows}
	outCE.Q2Result = smt.QueryOutput{Columns: ce.Q2Result.Columns, Rows: finalOut.Q2Rows}
	if finalOut.DiffReason != "" {
		outCE.DiffSummary = finalOut.DiffReason
	}
	outCE.Minimized = true
	outCE.LiveVerified = true
	outCE.LiveStatus = "confirmed"
	return &outCE, true, nil
}

// CompareOutcomes compares live-DB results (including asymmetric runtime errors) under bag or list semantics.
func CompareOutcomes(q1Rows [][]any, q1Err error, q2Rows [][]any, q2Err error, listSemantics bool) Outcome {
	out := Outcome{
		Q1Rows: q1Rows,
		Q2Rows: q2Rows,
	}
	if q1Err != nil {
		out.Q1Err = q1Err.Error()
	}
	if q2Err != nil {
		out.Q2Err = q2Err.Error()
	}
	if (q1Err != nil) != (q2Err != nil) {
		out.Confirmed = true
		if q1Err != nil {
			out.DiffReason = fmt.Sprintf("asymmetric runtime error: q1 failed (%s) while q2 succeeded", out.Q1Err)
		} else {
			out.DiffReason = fmt.Sprintf("asymmetric runtime error: q2 failed (%s) while q1 succeeded", out.Q2Err)
		}
		return out
	}
	if q1Err != nil && q2Err != nil {
		out.Confirmed = false
		out.DiffReason = "both queries raised runtime errors on this input"
		return out
	}

	if len(q1Rows) != len(q2Rows) {
		out.Confirmed = true
		out.DiffReason = fmt.Sprintf("live DB row count differs: q1 returns %d row(s), q2 returns %d row(s)", len(q1Rows), len(q2Rows))
		return out
	}
	if listSemantics {
		for i := range q1Rows {
			if canonicalRow(q1Rows[i]) != canonicalRow(q2Rows[i]) {
				out.Confirmed = true
				out.DiffReason = fmt.Sprintf("live DB row %d differs (list semantics): q1=%s vs q2=%s",
					i, canonicalRow(q1Rows[i]), canonicalRow(q2Rows[i]))
				return out
			}
		}
		out.Confirmed = false
		out.DiffReason = "live DB returned identical rows under list semantics (SMT counterexample was spurious)"
		return out
	}

	m1 := make(map[string]int, len(q1Rows))
	m2 := make(map[string]int, len(q2Rows))
	for _, r := range q1Rows {
		m1[canonicalRow(r)]++
	}
	for _, r := range q2Rows {
		m2[canonicalRow(r)]++
	}
	for k, c1 := range m1 {
		if m2[k] != c1 {
			out.Confirmed = true
			out.DiffReason = fmt.Sprintf("live DB bag differs on row %s: q1 has %d, q2 has %d", k, c1, m2[k])
			return out
		}
	}
	for k, c2 := range m2 {
		if m1[k] != c2 {
			out.Confirmed = true
			out.DiffReason = fmt.Sprintf("live DB bag differs on row %s: q1 has %d, q2 has %d", k, m1[k], c2)
			return out
		}
	}
	out.Confirmed = false
	out.DiffReason = "live DB returned identical row multisets (SMT counterexample was spurious)"
	return out
}

// OrderTablesForInsert orders tables so FK parent tables are populated before child tables.
func OrderTablesForInsert(tables []smt.CounterexampleTable, s *schema.Schema) []smt.CounterexampleTable {
	if s == nil || len(tables) <= 1 {
		return tables
	}
	byName := make(map[string]smt.CounterexampleTable, len(tables))
	deps := make(map[string][]string, len(tables))
	for _, t := range tables {
		name := strings.ToLower(t.Table)
		byName[name] = t
	}
	for _, c := range s.Constraints {
		if c.Kind == schema.ConstraintForeignKey {
			child := strings.ToLower(c.Table)
			parent := strings.ToLower(c.RefTable)
			if child != parent {
				if _, ok1 := byName[child]; ok1 {
					if _, ok2 := byName[parent]; ok2 {
						if !slices.Contains(deps[child], parent) {
							deps[child] = append(deps[child], parent)
						}
					}
				}
			}
		}
	}

	visited := make(map[string]int) // 0=unvisited, 1=visiting, 2=done
	var out []smt.CounterexampleTable
	var visit func(name string)
	visit = func(name string) {
		if visited[name] != 0 {
			return
		}
		visited[name] = 1
		for _, p := range deps[name] {
			visit(p)
		}
		visited[name] = 2
		out = append(out, byName[name])
	}
	names := make([]string, 0, len(tables))
	for _, t := range tables {
		names = append(names, strings.ToLower(t.Table))
	}
	sort.Strings(names)
	for _, n := range names {
		visit(n)
	}
	return out
}

// BuildInsertStatements renders SQL INSERT statements for a counterexample table.
func BuildInsertStatements(d dialect.Dialect, tbl smt.CounterexampleTable) []string {
	if len(tbl.Rows) == 0 {
		return nil
	}
	qIdent := func(id string) string {
		if d == dialect.MySQL {
			return "`" + strings.ReplaceAll(id, "`", "``") + "`"
		}
		return `"` + strings.ReplaceAll(id, `"`, `""`) + `"`
	}
	cols := make([]string, len(tbl.Columns))
	for i, c := range tbl.Columns {
		cols[i] = qIdent(c)
	}
	prefix := fmt.Sprintf("INSERT INTO %s (%s) VALUES ", qIdent(tbl.Table), strings.Join(cols, ", "))
	stmts := make([]string, 0, len(tbl.Rows))
	for _, row := range tbl.Rows {
		vals := make([]string, len(row))
		for i, v := range row {
			vals[i] = formatSQLLiteral(v)
		}
		stmts = append(stmts, prefix+"("+strings.Join(vals, ", ")+")")
	}
	return stmts
}

// SynthesizeDDL builds basic CREATE TABLE statements when only a JSON Schema (no raw DDL) is provided.
func SynthesizeDDL(d dialect.Dialect, s *schema.Schema) string {
	var b strings.Builder
	for _, tbl := range s.Tables {
		fmt.Fprintf(&b, "CREATE TABLE %s (\n", tbl.Name)
		for i, c := range tbl.Columns {
			if i > 0 {
				b.WriteString(",\n")
			}
			tp := c.RawType
			if tp == "" {
				tp = defaultSQLType(d, c)
			}
			fmt.Fprintf(&b, "  %s %s", c.Name, tp)
			if !c.Nullable {
				b.WriteString(" NOT NULL")
			}
		}
		b.WriteString("\n);\n")
	}
	return b.String()
}

// RewriteMySQLTempDDL converts `CREATE TABLE` into `CREATE TEMPORARY TABLE` for session isolation.
func RewriteMySQLTempDDL(ddl string) string {
	// Case-insensitive replacement of CREATE TABLE (preserving CREATE TEMPORARY TABLE if already present).
	tokens := strings.Fields(ddl)
	var out []string
	for i := 0; i < len(tokens); i++ {
		if strings.EqualFold(tokens[i], "CREATE") && i+1 < len(tokens) && strings.EqualFold(tokens[i+1], "TABLE") {
			out = append(out, "CREATE", "TEMPORARY", "TABLE")
			i++
			continue
		}
		out = append(out, tokens[i])
	}
	return strings.Join(out, " ")
}

func defaultSQLType(d dialect.Dialect, c schema.Column) string {
	switch c.Type {
	case schema.TypeInt:
		switch c.BitWidth {
		case 16:
			return "SMALLINT"
		case 64:
			return "BIGINT"
		default:
			return "INT"
		}
	case schema.TypeFloat:
		if c.Precision > 0 {
			return fmt.Sprintf("NUMERIC(%d, %d)", c.Precision, c.Scale)
		}
		return "DOUBLE PRECISION"
	case schema.TypeBool:
		return "BOOLEAN"
	case schema.TypeDate:
		return "DATE"
	case schema.TypeTimestamp:
		return "TIMESTAMP"
	default:
		if d == dialect.MySQL {
			return "VARCHAR(255)"
		}
		return "TEXT"
	}
}

func formatSQLLiteral(v any) string {
	if v == nil {
		return "NULL"
	}
	switch x := v.(type) {
	case bool:
		if x {
			return "TRUE"
		}
		return "FALSE"
	case int:
		return strconv.Itoa(x)
	case int64:
		return strconv.FormatInt(x, 10)
	case float64:
		return strconv.FormatFloat(x, 'f', -1, 64)
	case string:
		return "'" + strings.ReplaceAll(x, "'", "''") + "'"
	default:
		return fmt.Sprintf("'%v'", x)
	}
}

func queryWithSavepoint(ctx context.Context, tx *sql.Tx, sp, query string) ([][]any, error) {
	if _, err := tx.ExecContext(ctx, "SAVEPOINT "+sp); err != nil {
		return nil, err
	}
	rows, err := tx.QueryContext(ctx, query)
	if err != nil {
		_, _ = tx.ExecContext(ctx, "ROLLBACK TO SAVEPOINT "+sp)
		return nil, err
	}
	res, scanErr := scanAllRows(rows)
	rows.Close()
	if scanErr != nil {
		_, _ = tx.ExecContext(ctx, "ROLLBACK TO SAVEPOINT "+sp)
		return nil, scanErr
	}
	_, _ = tx.ExecContext(ctx, "RELEASE SAVEPOINT "+sp)
	return res, nil
}

func execSelect(ctx context.Context, conn *sql.Conn, query string) ([][]any, error) {
	rows, err := conn.QueryContext(ctx, query)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	return scanAllRows(rows)
}

func scanAllRows(rows *sql.Rows) ([][]any, error) {
	cols, err := rows.Columns()
	if err != nil {
		return nil, err
	}
	var out [][]any
	for rows.Next() {
		raw := make([]any, len(cols))
		ptrs := make([]any, len(cols))
		for i := range raw {
			ptrs[i] = &raw[i]
		}
		if err := rows.Scan(ptrs...); err != nil {
			return nil, err
		}
		norm := make([]any, len(cols))
		for i, v := range raw {
			if b, ok := v.([]byte); ok {
				norm[i] = string(b)
			} else {
				norm[i] = v
			}
		}
		out = append(out, norm)
	}
	return out, rows.Err()
}

func canonicalRow(r []any) string {
	parts := make([]string, len(r))
	for i, v := range r {
		if v == nil {
			parts[i] = "NULL"
		} else {
			parts[i] = fmt.Sprintf("%v", v)
		}
	}
	return "(" + strings.Join(parts, ", ") + ")"
}

func cloneTables(in []smt.CounterexampleTable) []smt.CounterexampleTable {
	out := make([]smt.CounterexampleTable, len(in))
	for i, t := range in {
		rows := make([][]any, len(t.Rows))
		for r, row := range t.Rows {
			cp := make([]any, len(row))
			copy(cp, row)
			rows[r] = cp
		}
		out[i] = smt.CounterexampleTable{
			Table:   t.Table,
			Columns: slices.Clone(t.Columns),
			Rows:    rows,
		}
	}
	return out
}

func splitSQLStatements(ddl string) []string {
	var out []string
	var cur strings.Builder
	inSingle := false
	inDouble := false
	inBacktick := false
	for i := 0; i < len(ddl); i++ {
		c := ddl[i]
		if !inSingle && !inDouble && !inBacktick && c == '-' && i+1 < len(ddl) && ddl[i+1] == '-' {
			for i < len(ddl) && ddl[i] != '\n' {
				i++
			}
			continue
		}
		if c == '\'' && !inDouble && !inBacktick {
			cur.WriteByte(c)
			if inSingle && i+1 < len(ddl) && ddl[i+1] == '\'' {
				i++
				cur.WriteByte(ddl[i])
				continue
			}
			inSingle = !inSingle
			continue
		}
		if c == '"' && !inSingle && !inBacktick {
			inDouble = !inDouble
			cur.WriteByte(c)
			continue
		}
		if c == '`' && !inSingle && !inDouble {
			inBacktick = !inBacktick
			cur.WriteByte(c)
			continue
		}
		if c == ';' && !inSingle && !inDouble && !inBacktick {
			if s := strings.TrimSpace(cur.String()); s != "" {
				out = append(out, s)
			}
			cur.Reset()
			continue
		}
		cur.WriteByte(c)
	}
	if s := strings.TrimSpace(cur.String()); s != "" {
		out = append(out, s)
	}
	return out
}

func randHex(n int) string {
	b := make([]byte, n)
	_, _ = rand.Read(b)
	return hex.EncodeToString(b)
}
