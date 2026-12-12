package validator

import (
	"context"
	"crypto/rand"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"slices"
	"sort"
	"strconv"
	"strings"

	"eql/pkg/dialect"
	"eql/pkg/schema"
	"eql/pkg/smt"
)

// Outcome describes the ground-truth result of executing Q1 and Q2 on a concrete database.
type Outcome struct {
	Confirmed    bool    `json:"confirmed"`
	Inconclusive bool    `json:"inconclusive,omitempty"`
	Q1Rows       [][]any `json:"q1_rows,omitempty"`
	Q2Rows       [][]any `json:"q2_rows,omitempty"`
	Q1Err        string  `json:"q1_err,omitempty"`
	Q2Err        string  `json:"q2_err,omitempty"`
	DiffReason   string  `json:"diff_reason,omitempty"`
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

// CandidateValidator can replay symbolic bindings, including NULL and arrays.
type CandidateValidator interface {
	ValidateCandidate(context.Context, dialect.Dialect, string, *schema.Schema, string, string, *smt.Counterexample, bool) (Outcome, error)
}

// ValidateCandidate preserves compatibility with table-only validators without
// ever silently discarding parameters.
func ValidateCandidate(ctx context.Context, v Validator, d dialect.Dialect, ddl string, s *schema.Schema, q1, q2 string, ce *smt.Counterexample, list bool) (Outcome, error) {
	if ce == nil || v == nil {
		return Outcome{Inconclusive: true}, fmt.Errorf("missing validator or counterexample")
	}
	var out Outcome
	var err error
	if cv, ok := v.(CandidateValidator); ok {
		out, err = cv.ValidateCandidate(ctx, d, ddl, s, q1, q2, ce, list)
	} else if len(ce.Params) != 0 {
		return Outcome{Inconclusive: true}, fmt.Errorf("validator cannot replay parameters")
	} else {
		out, err = v.Validate(ctx, d, ddl, s, q1, q2, ce.Tables, list)
	}
	if err != nil || out.Inconclusive || (out.Q1Err != "" && out.Q2Err != "") {
		out.Confirmed = false
		out.Inconclusive = true
	}
	return out, err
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
	return v.ValidateCandidate(ctx, d, ddl, s, q1, q2, &smt.Counterexample{Tables: tables}, listSemantics)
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
	replay := func(tables []smt.CounterexampleTable) (Outcome, error) {
		trial := *ce
		trial.Tables = tables
		return ValidateCandidate(ctx, v, d, ddl, s, q1, q2, &trial, listSemantics)
	}
	changed := false
	improved := true
	for improved {
		improved = false
		for ti := range cur {
			for ri := len(cur[ti].Rows) - 1; ri >= 0; ri-- {
				cand := cloneTables(cur)
				cand[ti].Rows = append(cand[ti].Rows[:ri], cand[ti].Rows[ri+1:]...)
				out, err := replay(cand)
				if err != nil {
					return ce, false, err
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
	finalOut, err := replay(cur)
	if err != nil || !finalOut.Confirmed {
		return ce, false, err
	}
	outCE := *ce
	outCE.Tables = cur
	outCE.Q1Error, outCE.Q2Error = finalOut.Q1Err, finalOut.Q2Err
	outCE.Q1Overflow, outCE.Q2Overflow = false, false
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

// CompareOutcomes also accepts untyped driver values from table-only validators.
func CompareOutcomes(a [][]any, aErr error, b [][]any, bErr error, list bool) Outcome {
	sets := [2]ResultSet{{Err: aErr}, {Err: bErr}}
	for i, rows := range [][][]any{a, b} {
		for _, row := range rows {
			cells := make([]Cell, len(row))
			for j, v := range row {
				c, err := cell(fmt.Sprintf("%T", v), v)
				if err != nil {
					return Outcome{Inconclusive: true, DiffReason: err.Error()}
				}
				cells[j] = c
			}
			sets[i].Rows = append(sets[i].Rows, cells)
		}
	}
	out := outcome(sets, list)
	out.Q1Rows, out.Q2Rows = a, b
	return out
}

func outcome(sets [2]ResultSet, list bool) Outcome {
	a, b := sets[0], sets[1]
	out := Outcome{Q1Rows: a.values(), Q2Rows: b.values()}
	if a.Err != nil {
		out.Q1Err = a.Err.Error()
	}
	if b.Err != nil {
		out.Q2Err = b.Err.Error()
	}
	m, err := Compare(a, b, list)
	if err != nil {
		out.Inconclusive, out.DiffReason = true, err.Error()
	} else if m != nil {
		detail, _ := json.Marshal(m)
		out.Confirmed, out.DiffReason = true, "live DB mismatch: "+string(detail)
	} else {
		out.DiffReason = "live DB returned identical typed results"
	}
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
	cols := make([]string, len(tbl.Columns))
	for i, c := range tbl.Columns {
		cols[i] = ident(d, c)
	}
	prefix := fmt.Sprintf("INSERT INTO %s (%s) VALUES ", ident(d, tbl.Table), strings.Join(cols, ", "))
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

func ident(d dialect.Dialect, id string) string {
	if d == dialect.MySQL {
		return "`" + strings.ReplaceAll(id, "`", "``") + "`"
	}
	return `"` + strings.ReplaceAll(id, `"`, `""`) + `"`
}

// SynthesizeDDL builds basic CREATE TABLE statements when only a JSON Schema (no raw DDL) is provided.
func SynthesizeDDL(d dialect.Dialect, s *schema.Schema) string {
	var b strings.Builder
	quoted := func(cols []string) string {
		names := make([]string, len(cols))
		for i, c := range cols {
			names[i] = ident(d, c)
		}
		return "(" + strings.Join(names, ", ") + ")"
	}
	for _, tbl := range s.Tables {
		fmt.Fprintf(&b, "CREATE TABLE %s (\n", ident(d, tbl.Name))
		for i, c := range tbl.Columns {
			if i > 0 {
				b.WriteString(",\n")
			}
			tp := c.RawType
			if tp == "" {
				tp = defaultSQLType(d, c)
			}
			fmt.Fprintf(&b, "  %s %s", ident(d, c.Name), tp)
			if c.Collation != "" {
				fmt.Fprintf(&b, " COLLATE %s", ident(d, c.Collation))
			}
			if s.IsNotNull(tbl.Name, c.Name) {
				b.WriteString(" NOT NULL")
			}
		}
		for _, con := range s.Constraints {
			if !strings.EqualFold(con.Table, tbl.Name) {
				continue
			}
			switch con.Kind {
			case schema.ConstraintPrimaryKey:
				fmt.Fprintf(&b, ",\n  PRIMARY KEY %s", quoted(con.Columns))
			case schema.ConstraintUnique:
				distinct := ""
				if con.NullsNotDistinct {
					distinct = "NULLS NOT DISTINCT "
				}
				fmt.Fprintf(&b, ",\n  UNIQUE %s%s", distinct, quoted(con.Columns))
			case schema.ConstraintForeignKey:
				fmt.Fprintf(&b, ",\n  FOREIGN KEY %s REFERENCES %s %s", quoted(con.Columns), ident(d, con.RefTable), quoted(con.RefColumns))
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

func randHex(n int) string {
	b := make([]byte, n)
	_, _ = rand.Read(b)
	return hex.EncodeToString(b)
}
