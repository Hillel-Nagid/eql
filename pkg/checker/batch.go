package checker

import (
	"context"
	"fmt"
	"regexp"
	"strings"
	"time"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
	"eql/pkg/schema"
)

// BatchItemMode describes how an application consumes each per-parent query result
// in an N+1 loop vs its batched replacement.
type BatchItemMode string

const (
	BatchModeAllRows     BatchItemMode = "all_rows"
	BatchModeFirstRow    BatchItemMode = "first_row"
	BatchModeScalarValue BatchItemMode = "scalar_value"
	BatchModeExistsBool  BatchItemMode = "exists_bool"
)

// BatchRequest verifies that replacing a per-item N+1 query (QPerItem executed once
// per parent key) with a single batched query (QBatch keyed by BatchKeyColumn) is
// semantically equivalent across all databases up to MaxBound.
type BatchRequest struct {
	Dialect           dialect.Dialect `json:"dialect"`
	Schema            *schema.Schema  `json:"schema,omitempty"`
	DDL               string          `json:"ddl,omitempty"`
	QPerItem          string          `json:"q_per_item"`
	QBatch            string          `json:"q_batch"`
	ParentParam       string          `json:"parent_param,omitempty"`        // default "$1" (PG) or "?" (MySQL)
	ParentKeyType     string          `json:"parent_key_type,omitempty"`     // optional SQL type, e.g. "BIGINT", "UUID", "VARCHAR(64)"
	ParentUnique      *bool           `json:"parent_unique,omitempty"`       // whether parent keys are unique (default true)
	BatchKeyColumn    string          `json:"batch_key_column"`              // output column in QBatch matching the parent key
	BatchParam        string          `json:"batch_param,omitempty"`         // optional array/slice param in QBatch (e.g. "$1", "sqlc.slice('ids')")
	ItemMode          BatchItemMode   `json:"item_mode,omitempty"`           // all_rows | first_row | scalar_value | exists_bool
	MissingKeyDefault string          `json:"missing_key_default,omitempty"` // EMPTY_SET | NULL | 0 | FALSE | <SQL literal>
	MaxBound          int             `json:"max_bound,omitempty"`
	AutoBound         bool            `json:"auto_bound,omitempty"`
	TimeoutPerN       time.Duration   `json:"timeout_per_n,omitempty"`
	StrictNumeric     bool            `json:"strict_numeric,omitempty"`
	StrictOrderBy     bool            `json:"strict_order_by,omitempty"`
	Minimize          bool            `json:"minimize_counterexample,omitempty"`
	ValidateDSN       string          `json:"validate_dsn,omitempty"`
	Z3Binary          string          `json:"z3_binary,omitempty"`
}

const virtualParentsTable = "_eql_parents"
const virtualParentKeyCol = "_k"

func resolveSchema(d dialect.Dialect, s *schema.Schema, ddl string) (*schema.Schema, []frontend.Issue) {
	if s != nil {
		s.Normalize()
		return s, nil
	}
	if strings.TrimSpace(ddl) == "" {
		return nil, []frontend.Issue{{
			Code:     frontend.CodeMissingSchema,
			Severity: frontend.SeverityBlocking,
			Category: frontend.CategorySchema,
			Query:    "schema",
			Feature:  "SCHEMA",
			Message:  "schema with at least one table is required",
			Hint:     "supply table definitions via --ddl or --schema",
		}}
	}
	parsed, _, err := schema.ParseDDL(d, ddl)
	if err != nil {
		return nil, []frontend.Issue{{
			Code:     frontend.CodeSyntaxError,
			Severity: frontend.SeverityBlocking,
			Category: frontend.CategorySchema,
			Query:    "schema",
			Feature:  "DDL",
			Message:  err.Error(),
		}}
	}
	return parsed, nil
}

// CheckBatch verifies semantic equivalence between an N+1 per-item query and a batched query.
func CheckBatch(ctx context.Context, req BatchRequest) Result {
	start := time.Now()
	d, err := dialect.Parse(string(req.Dialect))
	if err != nil {
		return Result{
			Verdict:    VerdictInvalidQuery,
			NextAction: ActionFixQueryOrSchema,
			Summary:    err.Error(),
			BlockingIssues: []frontend.Issue{{
				Code:     frontend.CodeSyntaxError,
				Severity: frontend.SeverityBlocking,
				Category: frontend.CategorySyntax,
				Query:    "batch",
				Message:  err.Error(),
			}},
			TotalElapsedMS: time.Since(start).Milliseconds(),
		}
	}
	if req.MaxBound <= 0 {
		req.MaxBound = DefaultMaxBound
	}
	if req.ItemMode == "" {
		req.ItemMode = BatchModeAllRows
	}
	parentUnique := true
	if req.ParentUnique != nil {
		parentUnique = *req.ParentUnique
	}
	parentParam := strings.TrimSpace(req.ParentParam)
	if parentParam == "" {
		if d == dialect.Postgres {
			parentParam = "$1"
		} else {
			parentParam = "?"
		}
	}
	batchKeyCol := strings.ToLower(strings.TrimSpace(req.BatchKeyColumn))
	if batchKeyCol == "" {
		return Result{
			Verdict:    VerdictInvalidQuery,
			NextAction: ActionFixQueryOrSchema,
			Dialect:    d,
			Summary:    "batch_key_column is required for check-batch",
			BlockingIssues: []frontend.Issue{{
				Code:     frontend.CodeSyntaxError,
				Severity: frontend.SeverityBlocking,
				Category: frontend.CategorySchema,
				Query:    "q_batch",
				Message:  "batch_key_column must specify the output column of q_batch that maps back to each parent key",
			}},
			TotalElapsedMS: time.Since(start).Milliseconds(),
		}
	}

	// 1. Resolve base schema.
	baseSchema, schemaIssues := resolveSchema(d, req.Schema, req.DDL)
	if len(schemaIssues) > 0 {
		return Result{
			Verdict:        VerdictInvalidQuery,
			NextAction:     ActionFixQueryOrSchema,
			Dialect:        d,
			RequestedBound: req.MaxBound,
			Summary:        schemaIssues[0].Message,
			BlockingIssues: schemaIssues,
			TotalElapsedMS: time.Since(start).Milliseconds(),
		}
	}

	// 2. Clean trailing semicolons and substitute batch/parent parameters.
	qPerItemRaw := stripTrailingSemicolon(req.QPerItem)
	qBatchRaw := stripTrailingSemicolon(req.QBatch)
	qPerItemLifted := replaceSQLToken(qPerItemRaw, parentParam, virtualParentsTable+"."+virtualParentKeyCol)
	qBatchLifted := qBatchRaw
	if bp := strings.TrimSpace(req.BatchParam); bp != "" {
		qBatchLifted = rewriteBatchParamFilter(qBatchRaw, bp, virtualParentsTable, virtualParentKeyCol)
	}

	// 3. Determine parent key SQL type (explicit or inferred from QBatch's BatchKeyColumn).
	parentKeyType := strings.TrimSpace(req.ParentKeyType)
	if parentKeyType == "" {
		parentKeyType = inferBatchKeyRawType(d, baseSchema, qBatchLifted, batchKeyCol)
	}

	// 4. Build augmented schema containing virtual `_eql_parents(_k <type> NOT NULL [PRIMARY KEY])`.
	augSchema := cloneSchemaWithParents(baseSchema, parentKeyType, parentUnique)
	augDDL := ""
	if strings.TrimSpace(req.DDL) != "" {
		pkClause := ""
		if parentUnique {
			pkClause = " PRIMARY KEY"
		}
		augDDL = strings.TrimSpace(req.DDL) + fmt.Sprintf("\nCREATE TABLE %s (%s %s NOT NULL%s);\n",
			virtualParentsTable, virtualParentKeyCol, parentKeyType, pkClause)
	}

	// 5. Analyze QBatch to inspect its output columns & verify BatchKeyColumn exists.
	batchAnalysis := frontend.AnalyzeSingle(d, "q_batch", qBatchLifted, augSchema)
	if batchAnalysis.HasBlocking() || batchAnalysis.IR == nil {
		return Result{
			Verdict:        VerdictInvalidQuery,
			NextAction:     ActionFixQueryOrSchema,
			Dialect:        d,
			RequestedBound: req.MaxBound,
			Summary:        "q_batch failed static analysis",
			BlockingIssues: batchAnalysis.Issues,
			TotalElapsedMS: time.Since(start).Milliseconds(),
		}
	}
	batchAttrs := batchAnalysis.IR.OutputAttrs()
	keyIdx := -1
	var valColNames []string
	for i, a := range batchAttrs {
		if strings.EqualFold(a.Name, batchKeyCol) {
			keyIdx = i
		} else {
			valColNames = append(valColNames, a.Name)
		}
	}
	if keyIdx < 0 {
		return Result{
			Verdict:    VerdictInvalidQuery,
			NextAction: ActionFixQueryOrSchema,
			Dialect:    d,
			Summary:    fmt.Sprintf("batch_key_column %q not found in q_batch output columns", req.BatchKeyColumn),
			BlockingIssues: []frontend.Issue{{
				Code:     frontend.CodeUnknownColumn,
				Severity: frontend.SeverityBlocking,
				Category: frontend.CategorySchema,
				Query:    "q_batch",
				Message:  fmt.Sprintf("batch_key_column %q is not among q_batch output columns", req.BatchKeyColumn),
			}},
			TotalElapsedMS: time.Since(start).Milliseconds(),
		}
	}

	// 6. For single-row modes (first_row / scalar_value), verify QBatch emits at most
	// one row per parent key (catches silent map/keyBy overwrites!).
	if req.ItemMode == BatchModeFirstRow || req.ItemMode == BatchModeScalarValue {
		dupQ1 := fmt.Sprintf(
			"SELECT _eql_b.%s FROM (%s) AS _eql_b JOIN %s ON %s.%s = _eql_b.%s GROUP BY _eql_b.%s HAVING COUNT(*) > 1",
			batchKeyCol, qBatchLifted, virtualParentsTable, virtualParentsTable, virtualParentKeyCol, batchKeyCol, batchKeyCol,
		)
		dupQ2 := fmt.Sprintf("SELECT %s FROM %s WHERE 1 = 0", virtualParentKeyCol, virtualParentsTable)
		dupBound := req.MaxBound
		if dupBound < 2 {
			dupBound = 2
		}
		dupRes := Check(ctx, Request{
			Dialect:                d,
			Schema:                 augSchema,
			DDL:                    augDDL,
			Q1:                     dupQ1,
			Q2:                     dupQ2,
			MaxBound:               dupBound,
			AutoBound:              req.AutoBound,
			TimeoutPerN:            req.TimeoutPerN,
			StrictNumeric:          req.StrictNumeric,
			MinimizeCounterexample: req.Minimize,
			ValidateDSN:            req.ValidateDSN,
			Z3Binary:               req.Z3Binary,
		})
		if dupRes.Verdict == VerdictNotEquivalent {
			dupRes.Summary = fmt.Sprintf("NOT_EQUIVALENT: q_batch can emit duplicate rows for the same batch_key_column %q under mode %q (causes silent map/keyBy overwrite)", batchKeyCol, req.ItemMode)
			dupRes.NextAction = ActionFixFromCounterex
			if dupRes.Counterexample != nil {
				dupRes.Counterexample.DiffSummary = fmt.Sprintf("q_batch produced >1 row for the same %s key (violates %s uniqueness)", batchKeyCol, req.ItemMode)
			}
			dupRes.TotalElapsedMS = time.Since(start).Milliseconds()
			return dupRes
		}
	}

	// 7. Lift (QPerItem, QBatch) into an equivalent relational pair (liftedQ1, liftedQ2).
	var liftedQ1, liftedQ2 string
	missingDef := strings.TrimSpace(req.MissingKeyDefault)

	switch req.ItemMode {
	case BatchModeAllRows:
		batchProj := formatBatchProjections("_eql_b", valColNames, "")
		if strings.EqualFold(missingDef, "NULL") {
			liftedQ1 = fmt.Sprintf(
				"SELECT %s.%s, _eql_item.* FROM %s LEFT JOIN LATERAL (%s) AS _eql_item ON TRUE",
				virtualParentsTable, virtualParentKeyCol, virtualParentsTable, qPerItemLifted,
			)
			liftedQ2 = fmt.Sprintf(
				"SELECT %s.%s%s FROM %s LEFT JOIN (%s) AS _eql_b ON %s.%s = _eql_b.%s",
				virtualParentsTable, virtualParentKeyCol, batchProj, virtualParentsTable, qBatchLifted,
				virtualParentsTable, virtualParentKeyCol, batchKeyCol,
			)
		} else {
			liftedQ1 = fmt.Sprintf(
				"SELECT %s.%s, _eql_item.* FROM %s JOIN LATERAL (%s) AS _eql_item ON TRUE",
				virtualParentsTable, virtualParentKeyCol, virtualParentsTable, qPerItemLifted,
			)
			liftedQ2 = fmt.Sprintf(
				"SELECT %s.%s%s FROM %s JOIN (%s) AS _eql_b ON %s.%s = _eql_b.%s",
				virtualParentsTable, virtualParentKeyCol, batchProj, virtualParentsTable, qBatchLifted,
				virtualParentsTable, virtualParentKeyCol, batchKeyCol,
			)
		}

	case BatchModeFirstRow:
		batchProj := formatBatchProjections("_eql_b", valColNames, "")
		liftedQ1 = fmt.Sprintf(
			"SELECT %s.%s, _eql_item.* FROM %s LEFT JOIN LATERAL (%s) AS _eql_item ON TRUE",
			virtualParentsTable, virtualParentKeyCol, virtualParentsTable, qPerItemLifted,
		)
		liftedQ2 = fmt.Sprintf(
			"SELECT %s.%s%s FROM %s LEFT JOIN (%s) AS _eql_b ON %s.%s = _eql_b.%s",
			virtualParentsTable, virtualParentKeyCol, batchProj, virtualParentsTable, qBatchLifted,
			virtualParentsTable, virtualParentKeyCol, batchKeyCol,
		)

	case BatchModeScalarValue:
		if len(valColNames) != 1 {
			return Result{
				Verdict:    VerdictInvalidQuery,
				NextAction: ActionFixQueryOrSchema,
				Dialect:    d,
				Summary:    fmt.Sprintf("scalar_value mode expects q_batch to project exactly 1 value column besides %q, got %d", batchKeyCol, len(valColNames)),
				BlockingIssues: []frontend.Issue{{
					Code:     frontend.CodeColumnCountMismatch,
					Severity: frontend.SeverityBlocking,
					Category: frontend.CategorySemantics,
					Query:    "q_batch",
					Message:  fmt.Sprintf("scalar_value mode requires q_batch to return (batch_key_column, value_column); found %d value columns", len(valColNames)),
				}},
				TotalElapsedMS: time.Since(start).Milliseconds(),
			}
		}
		valExpr := fmt.Sprintf("_eql_b.%s", valColNames[0])
		if missingDef != "" && !strings.EqualFold(missingDef, "NULL") && !strings.EqualFold(missingDef, "EMPTY_SET") {
			valExpr = fmt.Sprintf("COALESCE(%s, %s)", valExpr, missingDef)
		}
		liftedQ1 = fmt.Sprintf(
			"SELECT %s.%s, (%s) AS _val FROM %s",
			virtualParentsTable, virtualParentKeyCol, qPerItemLifted, virtualParentsTable,
		)
		liftedQ2 = fmt.Sprintf(
			"SELECT %s.%s, %s AS _val FROM %s LEFT JOIN (%s) AS _eql_b ON %s.%s = _eql_b.%s",
			virtualParentsTable, virtualParentKeyCol, valExpr, virtualParentsTable, qBatchLifted,
			virtualParentsTable, virtualParentKeyCol, batchKeyCol,
		)

	case BatchModeExistsBool:
		liftedQ1 = fmt.Sprintf(
			"SELECT %s.%s, EXISTS (%s) AS _exists FROM %s",
			virtualParentsTable, virtualParentKeyCol, qPerItemLifted, virtualParentsTable,
		)
		liftedQ2 = fmt.Sprintf(
			"SELECT %s.%s, EXISTS (SELECT 1 FROM (%s) AS _eql_b WHERE _eql_b.%s = %s.%s) AS _exists FROM %s",
			virtualParentsTable, virtualParentKeyCol, qBatchLifted, batchKeyCol, virtualParentsTable, virtualParentKeyCol, virtualParentsTable,
		)

	default:
		return Result{
			Verdict:        VerdictInvalidQuery,
			NextAction:     ActionFixQueryOrSchema,
			Dialect:        d,
			Summary:        fmt.Sprintf("unsupported item_mode %q (expected all_rows, first_row, scalar_value, or exists_bool)", req.ItemMode),
			TotalElapsedMS: time.Since(start).Milliseconds(),
		}
	}

	res := Check(ctx, Request{
		Dialect:                d,
		Schema:                 augSchema,
		DDL:                    augDDL,
		Q1:                     liftedQ1,
		Q2:                     liftedQ2,
		MaxBound:               req.MaxBound,
		AutoBound:              req.AutoBound,
		TimeoutPerN:            req.TimeoutPerN,
		StrictNumeric:          req.StrictNumeric,
		StrictOrderBy:          req.StrictOrderBy,
		MinimizeCounterexample: req.Minimize,
		ValidateDSN:            req.ValidateDSN,
		Z3Binary:               req.Z3Binary,
	})
	res.TotalElapsedMS = time.Since(start).Milliseconds()
	return res
}

func formatBatchProjections(alias string, valCols []string, coalesceDefault string) string {
	if len(valCols) == 0 {
		return ""
	}
	var b strings.Builder
	for _, c := range valCols {
		if coalesceDefault != "" {
			fmt.Fprintf(&b, ", COALESCE(%s.%s, %s)", alias, c, coalesceDefault)
		} else {
			fmt.Fprintf(&b, ", %s.%s", alias, c)
		}
	}
	return b.String()
}

func stripTrailingSemicolon(sql string) string {
	return strings.TrimRight(strings.TrimSpace(sql), "; \t\r\n")
}

func cloneSchemaWithParents(base *schema.Schema, rawType string, unique bool) *schema.Schema {
	cp := &schema.Schema{
		Tables:      make([]schema.Table, 0, len(base.Tables)+1),
		Constraints: append([]schema.Constraint(nil), base.Constraints...),
	}
	cp.Tables = append(cp.Tables, base.Tables...)
	bw, prec, scale := schema.ParseNumericSpec(rawType)
	tbl := schema.Table{
		Name: virtualParentsTable,
		Columns: []schema.Column{{
			Name:      virtualParentKeyCol,
			Type:      schema.NormalizeSQLType(rawType),
			RawType:   rawType,
			Nullable:  false,
			BitWidth:  bw,
			Precision: prec,
			Scale:     scale,
		}},
	}
	cp.Tables = append(cp.Tables, tbl)
	if unique {
		cp.Constraints = append(cp.Constraints, schema.Constraint{
			Kind:    schema.ConstraintPrimaryKey,
			Table:   virtualParentsTable,
			Columns: []string{virtualParentKeyCol},
		})
	}
	return cp
}

func inferBatchKeyRawType(d dialect.Dialect, base *schema.Schema, qBatch, keyCol string) string {
	probe := cloneSchemaWithParents(base, "BIGINT", true)
	sa := frontend.AnalyzeSingle(d, "q_batch_probe", qBatch, probe)
	if sa != nil && sa.IR != nil {
		for _, a := range sa.IR.OutputAttrs() {
			if strings.EqualFold(a.Name, keyCol) {
				switch a.Type {
				case schema.TypeString:
					return "VARCHAR(255)"
				case schema.TypeFloat:
					return "DOUBLE PRECISION"
				case schema.TypeBool:
					return "BOOLEAN"
				case schema.TypeDate:
					return "DATE"
				case schema.TypeTimestamp:
					return "TIMESTAMP"
				default:
					return "BIGINT"
				}
			}
		}
	}
	return "BIGINT"
}

// replaceSQLToken replaces occurrences of token outside quotes and SQL comments.
func replaceSQLToken(sql, token, replacement string) string {
	if token == "" {
		return sql
	}
	var out strings.Builder
	out.Grow(len(sql) + 32)
	n := len(sql)
	tl := len(token)
	i := 0
	for i < n {
		c := sql[i]
		if c == '-' && i+1 < n && sql[i+1] == '-' {
			start := i
			for i < n && sql[i] != '\n' {
				i++
			}
			out.WriteString(sql[start:i])
			continue
		}
		if c == '/' && i+1 < n && sql[i+1] == '*' {
			start := i
			i += 2
			for i+1 < n && !(sql[i] == '*' && sql[i+1] == '/') {
				i++
			}
			if i+1 < n {
				i += 2
			}
			out.WriteString(sql[start:i])
			continue
		}
		if c == '\'' || c == '"' || c == '`' {
			start := i
			q := c
			i++
			for i < n {
				if sql[i] == q {
					i++
					if i < n && sql[i] == q {
						i++
						continue
					}
					break
				}
				i++
			}
			out.WriteString(sql[start:i])
			continue
		}
		if i+tl <= n && strings.EqualFold(sql[i:i+tl], token) {
			// Ensure we don't match a prefix of a longer identifier/number (e.g. $1 vs $10).
			afterOK := i+tl == n || !isSQLIdentOrDigit(sql[i+tl])
			beforeOK := i == 0 || !isSQLIdentOrDigit(sql[i-1]) || token[0] == '$' || token[0] == '?' || token[0] == ':'
			if beforeOK && afterOK {
				out.WriteString(replacement)
				i += tl
				continue
			}
		}
		out.WriteByte(c)
		i++
	}
	return out.String()
}

func isSQLIdentOrDigit(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_'
}

// rewriteBatchParamFilter rewrites `= ANY(<batchParam>[::type[]])` and `IN (<batchParam>)`
// in QBatch into `IN (SELECT _k FROM _eql_parents)`.
func rewriteBatchParamFilter(sql, batchParam, parentsTbl, keyCol string) string {
	esc := regexp.QuoteMeta(batchParam)
	// = ANY($1::uuid[]) or = ANY($1)
	reAny := regexp.MustCompile(`(?i)=\s*ANY\s*\(\s*` + esc + `(?:\s*::\s*[a-zA-Z0-9_.\[\]\s]+)?\s*\)`)
	sub := fmt.Sprintf("IN (SELECT %s FROM %s)", keyCol, parentsTbl)
	out := reAny.ReplaceAllString(sql, sub)
	// IN (sqlc.slice('ids')) or IN (?)
	reIn := regexp.MustCompile(`(?i)\bIN\s*\(\s*` + esc + `\s*\)`)
	out = reIn.ReplaceAllString(out, sub)
	return out
}
