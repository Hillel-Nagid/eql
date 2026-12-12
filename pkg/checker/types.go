package checker

import (
	"time"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
	"eql/pkg/schema"
	"eql/pkg/smt"
	"eql/pkg/validator"
)

// Verdict is the top-level machine-readable decision for an LLM optimization loop.
type Verdict string

const (
	VerdictEquivalent        Verdict = "EQUIVALENT"
	VerdictEquivalentBounded Verdict = "EQUIVALENT_BOUNDED"
	VerdictNotEquivalent     Verdict = "NOT_EQUIVALENT"
	VerdictInvalidQuery      Verdict = "INVALID_QUERY"
	VerdictUnsupported       Verdict = "UNSUPPORTED"
	VerdictUnknown           Verdict = "UNKNOWN"
)

// NextAction suggests the immediate next step for an autonomous LLM query optimizer.
type NextAction string

const (
	// Deprecated: SQL evidence alone does not authorize shipping a rewrite.
	ActionAcceptRewrite    NextAction = "accept_rewrite"
	ActionBenchmark        NextAction = "benchmark"
	ActionDifferentialTest NextAction = "differential_test"
	ActionManualReview     NextAction = "manual_review"
	ActionCheck            NextAction = "check"
	ActionFixFromCounterex NextAction = "fix_rewrite_from_counterexample"
	ActionFixQueryOrSchema NextAction = "fix_query_or_schema"
	ActionFallbackDBTest   NextAction = "fallback_to_db_testing"
	ActionRetryOrFallback  NextAction = "retry_with_higher_timeout_or_db_test"
)

// Request configures one SQL equivalence verification run.
type Request struct {
	Dialect                dialect.Dialect      `json:"dialect"`
	DDL                    string               `json:"ddl,omitempty"`
	Schema                 *schema.Schema       `json:"schema,omitempty"`
	Q1                     string               `json:"q1"`
	Q2                     string               `json:"q2"`
	MaxBound               int                  `json:"max_bound,omitempty"`               // defaults to 3
	AutoBound              bool                 `json:"auto_bound,omitempty"`              // bump bound for LIMIT/HAVING/window thresholds
	AutoBoundCap           int                  `json:"auto_bound_cap,omitempty"`          // max auto-bumped bound (defaults to 6)
	StrictNumeric          bool                 `json:"strict_numeric,omitempty"`          // exact NUMERIC(p,s) scale & INT bit-width bounds
	CheckOverflow          bool                 `json:"check_overflow,omitempty"`          // detect asymmetric INT2/INT4/INT8 arithmetic overflow
	ValidateDSN            string               `json:"validate_dsn,omitempty"`            // optional live PG18/MySQL DSN for CEGAR validation
	LiveValidator          validator.Validator  `json:"-"`                                 // optional programmatic live validator (overrides ValidateDSN)
	MinimizeCounterexample bool                 `json:"minimize_counterexample,omitempty"` // 1-minimal delta-debugging on confirmed counterexamples
	MaxCEGARRounds         int                  `json:"max_cegar_rounds,omitempty"`        // max spurious CEGAR exclusions per bound (defaults to 3)
	TimeoutPerN            time.Duration        `json:"timeout_per_n,omitempty"`           // defaults to 5s
	StrictOrderBy          bool                 `json:"strict_order_by,omitempty"`
	StaticOnly             bool                 `json:"static_only,omitempty"` // inspect without running Z3
	Z3Binary               string               `json:"z3_binary,omitempty"`   // defaults to "z3"
	ApplicationContract    *ApplicationContract `json:"application_contract,omitempty"`
	TableBounds            map[string]int       `json:"table_bounds,omitempty"`
	MaxEncodingCost        int64                `json:"max_encoding_cost,omitempty"`
	RecursionBound         int                  `json:"recursion_bound,omitempty"`
	ParameterContract      *ParameterContract   `json:"parameter_contract,omitempty"`
	Bindings               map[string]string    `json:"bindings,omitempty"` // rewrite -> original
	ArrayBound             int                  `json:"array_bound,omitempty"`
	SymbolicNow            bool                 `json:"symbolic_now,omitempty"`
	TimeZone               string               `json:"time_zone,omitempty"`
	activation             *Condition
	engine                 *smt.Engine
}

// BoundTiming records solver performance at a single cardinality bound.
type BoundTiming struct {
	Bound        int             `json:"bound"`
	Status       string          `json:"status"`
	ElapsedMS    int64           `json:"elapsed_ms"`
	EncodingCost int64           `json:"encoding_cost,omitempty"`
	ProofScope   *smt.ProofScope `json:"proof_scope,omitempty"`
}

// Result is the structured, LLM-optimized output returned by Check.
type Result struct {
	Assessment
	Inspection          *Inspection         `json:"inspection,omitempty"`
	ContractDifferences []string            `json:"contract_differences,omitempty"`
	Verdict             Verdict             `json:"verdict"`
	NextAction          NextAction          `json:"next_action"`
	Summary             string              `json:"summary"`
	Dialect             dialect.Dialect     `json:"dialect"`
	Semantics           string              `json:"semantics,omitempty"` // "bag" or "list"
	Method              string              `json:"method"`              // "static", "canonical_ir", "bounded_smt"
	VerifiedBound       int                 `json:"verified_bound"`
	RequestedBound      int                 `json:"requested_bound"`
	EffectiveBound      int                 `json:"effective_bound,omitempty"`
	TableBounds         map[string]int      `json:"table_bounds,omitempty"`
	ArrayBounds         map[string]int      `json:"array_bounds,omitempty"`
	ParameterContract   *ParameterContract  `json:"parameter_contract,omitempty"`
	AutoBumpedBound     bool                `json:"auto_bumped_bound,omitempty"`
	RecommendedMinBound int                 `json:"recommended_min_bound,omitempty"`
	CEGARFilteredCount  int                 `json:"cegar_filtered_count,omitempty"`
	Counterexample      *smt.Counterexample `json:"counterexample,omitempty"`
	BlockingIssues      []frontend.Issue    `json:"blocking_issues,omitempty"`
	Caveats             []frontend.Issue    `json:"caveats,omitempty"`
	Bounds              []BoundTiming       `json:"bounds,omitempty"`
	TotalElapsedMS      int64               `json:"total_elapsed_ms"`
}
