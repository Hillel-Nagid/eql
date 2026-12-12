package frontend

import (
	"slices"
	"strings"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

// Severity indicates how an issue affects equivalence verification.
type Severity string

const (
	SeverityBlocking Severity = "blocking" // Prevents VeriEQL SMT verification
	SeverityCaveat   Severity = "caveat"   // Verification can run, but LLM must account for this limitation
	SeverityInfo     Severity = "info"     // Informational note
)

// Category groups issues by verification phase.
type Category string

const (
	CategorySyntax      Category = "syntax"
	CategorySchema      Category = "schema"
	CategoryUnsupported Category = "unsupported"
	CategoryLimitation  Category = "limitation"
	CategorySemantics   Category = "semantics"
)

// DiagnosticCode is a stable machine-readable identifier for LLM loops.
type DiagnosticCode string

const (
	CodeSyntaxError            DiagnosticCode = "SYNTAX_ERROR"
	CodeNonQueryStatement      DiagnosticCode = "NON_QUERY_STATEMENT"
	CodeMultipleStatements     DiagnosticCode = "MULTIPLE_STATEMENTS"
	CodeEmptyQuery             DiagnosticCode = "EMPTY_QUERY"
	CodeMissingSchema          DiagnosticCode = "MISSING_SCHEMA"
	CodeUnknownTable           DiagnosticCode = "UNKNOWN_TABLE"
	CodeUnknownColumn          DiagnosticCode = "UNKNOWN_COLUMN"
	CodeAmbiguousColumn        DiagnosticCode = "AMBIGUOUS_COLUMN"
	CodeColumnCountMismatch    DiagnosticCode = "COLUMN_COUNT_MISMATCH"
	CodeInvalidGroupBy         DiagnosticCode = "INVALID_GROUP_BY"
	CodeNestedAggregate        DiagnosticCode = "NESTED_AGGREGATE"
	CodeMissingFrom            DiagnosticCode = "MISSING_FROM"
	CodeCorrelatedSubquery     DiagnosticCode = "CORRELATED_SUBQUERY"
	CodeWindowFunction         DiagnosticCode = "WINDOW_FUNCTION"
	CodeRecursiveCTE           DiagnosticCode = "RECURSIVE_CTE"
	CodeLateralJoin            DiagnosticCode = "LATERAL_JOIN"
	CodeUnsupportedAggregate   DiagnosticCode = "UNSUPPORTED_AGGREGATE"
	CodeUnsupportedFunction    DiagnosticCode = "UNSUPPORTED_FUNCTION"
	CodeNonDeterministicFunc   DiagnosticCode = "NON_DETERMINISTIC_FUNCTION"
	CodePatternMatch           DiagnosticCode = "PATTERN_MATCH_UNSUPPORTED"
	CodeGroupingSets           DiagnosticCode = "GROUPING_SETS_UNSUPPORTED"
	CodeDistinctOn             DiagnosticCode = "DISTINCT_ON_UNSUPPORTED"
	CodeLockingClause          DiagnosticCode = "LOCKING_CLAUSE_UNSUPPORTED"
	CodeSelectInto             DiagnosticCode = "SELECT_INTO_UNSUPPORTED"
	CodeQuantifiedSubquery     DiagnosticCode = "QUANTIFIED_SUBQUERY_UNSUPPORTED"
	CodeAggregateFilter        DiagnosticCode = "AGGREGATE_FILTER_UNSUPPORTED"
	CodeUnsupportedExpr        DiagnosticCode = "UNSUPPORTED_EXPRESSION"
	CodeUnsupportedOperator    DiagnosticCode = "UNSUPPORTED_OPERATOR"
	CodeWithTiesUnsupported    DiagnosticCode = "WITH_TIES_UNSUPPORTED"
	CodeTableSampleUnsupported DiagnosticCode = "TABLESAMPLE_UNSUPPORTED"
	CodeSetReturningFunc       DiagnosticCode = "SET_RETURNING_FUNC_UNSUPPORTED"
	CodeSubqueryMultiColumn    DiagnosticCode = "SUBQUERY_MULTI_COLUMN"
	CodeAsymmetricOrderBy      DiagnosticCode = "ASYMMETRIC_ORDER_BY"
	CodeLimitWithoutOrderBy    DiagnosticCode = "LIMIT_WITHOUT_ORDER_BY"
	CodeSmallScopeThreshold    DiagnosticCode = "SMALL_SCOPE_THRESHOLD"
	CodeMissingConstraints     DiagnosticCode = "MISSING_INTEGRITY_CONSTRAINTS"
	CodeTimestampPrecision     DiagnosticCode = "TIMESTAMP_PRECISION_LOSS"
	CodeCollationCaveat        DiagnosticCode = "STRING_COLLATION_CAVEAT"
	CodeOrderByTiesCaveat      DiagnosticCode = "ORDER_BY_TIES_NON_DETERMINISTIC"
	CodeWindowTiesCaveat       DiagnosticCode = "WINDOW_ROW_NUMBER_TIES_NON_DETERMINISTIC"
	CodeFloatPrecisionCaveat   DiagnosticCode = "FLOAT_PRECISION_CAVEAT"
	CodeAutoBoundApplied       DiagnosticCode = "AUTO_BOUND_APPLIED"
	CodeUninterpretedFunction  DiagnosticCode = "UNINTERPRETED_FUNCTION_APPROXIMATION"
)

// Issue is a single static diagnostic produced during syntax, schema, or VeriEQL capability checks.
type Issue struct {
	Code     DiagnosticCode `json:"code"`
	Severity Severity       `json:"severity"`
	Category Category       `json:"category"`
	Query    string         `json:"query"` // "q1", "q2", or "pair"
	Feature  string         `json:"feature,omitempty"`
	Message  string         `json:"message"`
	Hint     string         `json:"hint,omitempty"`
}

// QueryProfile summarizes structural traits of a parsed query for bound estimation and diagnostics.
type QueryProfile struct {
	TablesReferenced   []string `json:"tables_referenced,omitempty"`
	OutputColumns      int      `json:"output_columns"`
	HasOrderBy         bool     `json:"has_order_by"`
	HasLimit           bool     `json:"has_limit"`
	MaxLimitOffset     int64    `json:"max_limit_offset,omitempty"`
	MaxCountThreshold  int64    `json:"max_count_threshold,omitempty"`
	MaxWindowThreshold int64    `json:"max_window_threshold,omitempty"`
	HasAggregates      bool     `json:"has_aggregates"`
	HasSubqueries      bool     `json:"has_subqueries"`
	HasCorrelatedSubq  bool     `json:"has_correlated_subquery"`
	HasWindowFunctions bool     `json:"has_window_functions"`
	HasRowNumber       bool     `json:"has_row_number"`
	HasCTEs            bool     `json:"has_ctes"`
	HasSetOps          bool     `json:"has_set_ops"`
	HasOuterJoin       bool     `json:"has_outer_join"`
	HasFloatOrAvg      bool     `json:"has_float_or_avg"`
	HasStringEquality  bool     `json:"has_string_equality"`
	HasImplicitCollate bool     `json:"has_implicit_collation"`
	HasTimestampColumn bool     `json:"has_timestamp_column"`
	HasSymbolicParams  bool     `json:"has_symbolic_params"`
	HasSymbolicLimit   bool     `json:"has_symbolic_limit"`
	UninterpretedFuncs []string `json:"uninterpreted_funcs,omitempty"`
}

// SingleAnalysis holds the lowered IR, profile, and issues for one SQL query.
type SingleAnalysis struct {
	QueryID    string
	IR         ir.Query
	Profile    QueryProfile
	Issues     []Issue
	Parameters []DriverParameter
}

// DriverParameter describes the original driver-facing binding before the verifier
// aligns parameters between two queries.
type DriverParameter struct {
	Index     int             `json:"index"`
	Name      string          `json:"name"`
	Nullable  bool            `json:"nullable"`
	Array     bool            `json:"array"`
	Type      schema.DataType `json:"type"`
	BitWidth  int             `json:"bit_width,omitempty"`
	Precision int             `json:"precision,omitempty"`
	Scale     int             `json:"scale,omitempty"`
	Unsigned  bool            `json:"unsigned,omitempty"`
}

func (a *SingleAnalysis) captureTypes(inputs map[string]*ParameterInput) {
	for i := range a.Parameters {
		p := &a.Parameters[i]
		if v := inputs[strings.ToLower(p.Name)]; v != nil {
			p.Type, p.BitWidth, p.Precision, p.Scale = v.Type, v.BitWidth, v.Precision, v.Scale
			p.Unsigned, p.Nullable, p.Array = v.Unsigned, v.Nullable, v.IsArray
		}
	}
}

func parameters(refs []*ir.ParamRef) []DriverParameter {
	var params []DriverParameter
	seen := make(map[int]int)
	for _, p := range refs {
		item := DriverParameter{p.Index, p.Name, p.Nullable, p.IsArray, p.Type, p.BitWidth, p.Precision, p.Scale, p.Unsigned}
		if i, ok := seen[p.Index]; ok {
			if params[i].Type == schema.TypeUnknown || item.Array {
				params[i] = item
			}
			continue
		}
		seen[p.Index] = len(params)
		params = append(params, item)
	}
	slices.SortFunc(params, func(a, b DriverParameter) int { return a.Index - b.Index })
	return params
}

// HasBlocking reports whether any blocking issue prevents SMT encoding.
func (a *SingleAnalysis) HasBlocking() bool {
	for _, iss := range a.Issues {
		if iss.Severity == SeverityBlocking {
			return true
		}
	}
	return false
}

// PairAnalysis holds the complete static verification result for (Q1, Q2).
type PairAnalysis struct {
	Q1                    *SingleAnalysis
	Q2                    *SingleAnalysis
	Issues                []Issue
	StructurallyIdentical bool
	UseListSemantics      bool
	RecommendedMinBound   int
}

// CanVerify reports whether both queries lowered cleanly with no blocking issues.
func (p *PairAnalysis) CanVerify() bool {
	return len(p.BlockingIssues()) == 0 && p.Q1 != nil && p.Q2 != nil && p.Q1.IR != nil && p.Q2.IR != nil
}

// BlockingIssues returns all blocking issues across Q1, Q2, and pair-level checks.
func (p *PairAnalysis) BlockingIssues() []Issue {
	var out []Issue
	for _, iss := range p.Issues {
		if iss.Severity == SeverityBlocking {
			out = append(out, iss)
		}
	}
	return out
}

// Caveats returns all non-blocking caveat issues.
func (p *PairAnalysis) Caveats() []Issue {
	var out []Issue
	for _, iss := range p.Issues {
		if iss.Severity == SeverityCaveat {
			out = append(out, iss)
		}
	}
	return out
}
