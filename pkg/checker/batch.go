package checker

import (
	"context"
	"fmt"
	"math"
	"slices"
	"strings"
	"time"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
	"eql/pkg/schema"
)

// BatchItemMode describes how the application consumes one parent's result.
type BatchItemMode string

const (
	BatchModeAllRows     BatchItemMode = "all_rows"
	BatchModeOrderedRows BatchItemMode = "ordered_rows"
	BatchModeTopK        BatchItemMode = "top_k"
	BatchModeFirstRow    BatchItemMode = "first_row"
	BatchModeScalarValue BatchItemMode = "scalar_value"
	BatchModeExistsBool  BatchItemMode = "exists_bool"
)

// BatchParentKey binds a parent column to a per-item parameter and to an
// output column of QBatch. BatchParam on a component denotes an independent
// slice; BatchRequest.BatchParam denotes a single slice of complete tuples.
type BatchParentKey struct {
	Column         string `json:"column,omitempty"`
	Param          string `json:"param,omitempty"`
	Type           string `json:"type,omitempty"`
	Nullable       bool   `json:"nullable,omitempty"`
	BatchKeyColumn string `json:"batch_key_column"`
	BatchParam     string `json:"batch_param,omitempty"`
}

// BatchParentAttribute is correlated with QPerItem but isn't part of the
// grouping key. Type is required for a virtual parent relation.
type BatchParentAttribute struct {
	Column   string `json:"column"`
	Param    string `json:"param"`
	Type     string `json:"type,omitempty"`
	Nullable bool   `json:"nullable,omitempty"`
}

type BatchRequest struct {
	Dialect           dialect.Dialect        `json:"dialect"`
	Schema            *schema.Schema         `json:"schema,omitempty"`
	DDL               string                 `json:"ddl,omitempty"`
	QPerItem          string                 `json:"q_per_item"`
	QBatch            string                 `json:"q_batch"`
	ParentQuery       string                 `json:"parent_query,omitempty"`
	ParentKeys        []BatchParentKey       `json:"parent_keys,omitempty"`
	ParentAttributes  []BatchParentAttribute `json:"parent_attributes,omitempty"`
	ParentParam       string                 `json:"parent_param,omitempty"`
	ParentKeyColumn   string                 `json:"parent_key_column,omitempty"`
	ParentKeyType     string                 `json:"parent_key_type,omitempty"`
	ParentKeyNullable bool                   `json:"parent_key_nullable,omitempty"`
	ParentUnique      *bool                  `json:"parent_unique,omitempty"` // virtual parents only, defaults to true
	BatchKeyColumn    string                 `json:"batch_key_column,omitempty"`
	BatchParam        string                 `json:"batch_param,omitempty"`
	ItemMode          BatchItemMode          `json:"item_mode,omitempty"`
	Grouping          string                 `json:"grouping,omitempty"` // group_by | key_by | first | last
	Ordered           bool                   `json:"ordered,omitempty"`
	TopK              int                    `json:"top_k,omitempty"`      // application takes the first K rows of each ordered group
	ChunkSize         int                    `json:"chunk_size,omitempty"` // concatenate batch results before grouping
	MissingKeyDefault string                 `json:"missing_key_default,omitempty"`
	MaxBound          int                    `json:"max_bound,omitempty"`
	AutoBound         bool                   `json:"auto_bound,omitempty"`
	TimeoutPerN       time.Duration          `json:"timeout_per_n,omitempty"`
	StrictNumeric     bool                   `json:"strict_numeric,omitempty"`
	StrictOrderBy     bool                   `json:"strict_order_by,omitempty"`
	Minimize          bool                   `json:"minimize_counterexample,omitempty"`
	ValidateDSN       string                 `json:"validate_dsn,omitempty"`
	Z3Binary          string                 `json:"z3_binary,omitempty"`
}

const virtualParentsTable = "_eql_parents"
const virtualParentKeyCol = "_k"

func resolveSchema(d dialect.Dialect, s *schema.Schema, ddl string) (*schema.Schema, []frontend.Issue) {
	if s != nil {
		s = cloneSchema(s)
		// Normalize updates column nullability and appends constraints. Keep
		// callers' shared schema snapshots read-only.
		cp := &schema.Schema{Tables: slices.Clone(s.Tables), Constraints: slices.Clone(s.Constraints)}
		for i := range cp.Tables {
			cp.Tables[i].Columns = slices.Clone(cp.Tables[i].Columns)
		}
		if err := cp.Normalize(); err != nil {
			return nil, []frontend.Issue{{Code: frontend.CodeSyntaxError, Severity: frontend.SeverityBlocking,
				Category: frontend.CategorySchema, Query: "schema", Message: err.Error()}}
		}
		return cp, nil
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

// CheckBatch checks the map's cardinality contract separately from the
// lifted per-parent observations. Neither obligation may be inconclusive.
func CheckBatch(ctx context.Context, req BatchRequest) (res Result) {
	defer func() { res.assess("batch") }()
	start := time.Now()
	defer func() { res.TotalElapsedMS = time.Since(start).Milliseconds() }()
	if req.MaxBound <= 0 {
		req.MaxBound = DefaultMaxBound
	}
	if req.Dialect == "" {
		req.Dialect = dialect.Postgres
	}
	d, err := dialect.Parse(string(req.Dialect))
	if err != nil {
		return req.invalid("batch", err.Error())
	}
	req.Dialect = d
	if err := req.defaults(); err != nil {
		return req.invalid("batch", err.Error())
	}
	base, issues := resolveSchema(d, req.Schema, req.DDL)
	if len(issues) > 0 {
		return req.blocked(issues)
	}
	p := batchPlan{BatchRequest: req}
	p.check = Request{
		Dialect: d, Schema: base, DDL: req.DDL, MaxBound: req.MaxBound,
		AutoBound: req.AutoBound, TimeoutPerN: req.TimeoutPerN,
		StrictNumeric: req.StrictNumeric, StrictOrderBy: req.StrictOrderBy,
		MinimizeCounterexample: req.Minimize, ValidateDSN: req.ValidateDSN, Z3Binary: req.Z3Binary,
	}
	if problem := p.prepare(); problem != nil {
		return *problem
	}
	return p.run(ctx)
}

func (req *BatchRequest) defaults() error {
	if req.ChunkSize < 0 || req.TopK < 0 {
		return fmt.Errorf("chunk_size and top_k must be positive when enabled")
	}
	if max(req.TopK, req.ChunkSize) == math.MaxInt {
		return fmt.Errorf("chunk_size or top_k is too large to bound")
	}
	switch req.ItemMode {
	case "", BatchModeAllRows:
		req.ItemMode = BatchModeAllRows
	case BatchModeTopK, BatchModeOrderedRows:
		if req.ItemMode == BatchModeTopK && req.TopK == 0 {
			return fmt.Errorf("top_k mode requires a positive top_k")
		}
		req.Ordered = true
		req.ItemMode = BatchModeAllRows
	case BatchModeFirstRow, BatchModeScalarValue, BatchModeExistsBool:
		if req.TopK != 0 || req.Ordered {
			return fmt.Errorf("ordered and top_k require collection mode")
		}
	default:
		return fmt.Errorf("unsupported item_mode %q", req.ItemMode)
	}
	if req.TopK > 0 {
		req.Ordered = true
	}
	switch req.Grouping {
	case "":
		req.Grouping = "group_by"
		if req.ItemMode == BatchModeFirstRow || req.ItemMode == BatchModeScalarValue {
			req.Grouping = "key_by"
		}
	case "group_by":
		if req.ItemMode == BatchModeFirstRow {
			req.Grouping = "first"
		} else if req.ItemMode == BatchModeScalarValue {
			return fmt.Errorf("scalar_value requires key_by, first or last grouping")
		}
	case "key_by", "first", "last":
	default:
		return fmt.Errorf("unsupported grouping %q", req.Grouping)
	}
	req.MissingKeyDefault = strings.TrimSpace(req.MissingKeyDefault)
	if len(req.ParentKeys) == 0 {
		req.ParentKeys = []BatchParentKey{{
			Column: req.ParentKeyColumn, Param: req.ParentParam, Type: req.ParentKeyType,
			Nullable: req.ParentKeyNullable, BatchKeyColumn: req.BatchKeyColumn,
		}}
		if req.ParentKeys[0].Column == "" && req.ParentQuery == "" {
			req.ParentKeys[0].Column = virtualParentKeyCol
		}
	} else {
		req.ParentKeys = append([]BatchParentKey(nil), req.ParentKeys...)
	}
	for i := range req.ParentKeys {
		k := &req.ParentKeys[i]
		if k.Column == "" {
			k.Column = k.BatchKeyColumn
		}
		if k.Param == "" {
			k.Param = fmt.Sprintf("$%d", i+1)
		}
		if !batchIdent.MatchString(k.BatchKeyColumn) {
			return fmt.Errorf("batch_key_column must name an output column of q_batch")
		}
	}
	return nil
}

func (req BatchRequest) invalid(query, message string) Result {
	return req.blocked([]frontend.Issue{{Code: frontend.CodeSyntaxError, Severity: frontend.SeverityBlocking,
		Category: frontend.CategorySemantics, Query: query, Message: message}})
}

func (req BatchRequest) blocked(issues []frontend.Issue) Result {
	res := Result{Verdict: VerdictInvalidQuery, NextAction: ActionFixQueryOrSchema, Method: "static",
		Dialect: req.Dialect, RequestedBound: req.MaxBound, Summary: issues[0].Message, BlockingIssues: issues}
	if hasUnsupportedOnly(issues) {
		res.Verdict, res.NextAction = VerdictUnsupported, ActionFallbackDBTest
	}
	return res
}
