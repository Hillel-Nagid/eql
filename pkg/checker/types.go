package checker

import (
	"time"

	"sqleql/pkg/dialect"
	"sqleql/pkg/frontend"
	"sqleql/pkg/schema"
	"sqleql/pkg/smt"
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
	ActionAcceptRewrite    NextAction = "accept_rewrite"
	ActionFixFromCounterex NextAction = "fix_rewrite_from_counterexample"
	ActionFixQueryOrSchema NextAction = "fix_query_or_schema"
	ActionFallbackDBTest   NextAction = "fallback_to_db_testing"
	ActionRetryOrFallback  NextAction = "retry_with_higher_timeout_or_db_test"
)

// Request configures one SQL equivalence verification run.
type Request struct {
	Dialect       dialect.Dialect `json:"dialect"`
	DDL           string          `json:"ddl,omitempty"`
	Schema        *schema.Schema  `json:"schema,omitempty"`
	Q1            string          `json:"q1"`
	Q2            string          `json:"q2"`
	MaxBound      int             `json:"max_bound,omitempty"`      // defaults to 3
	TimeoutPerN   time.Duration   `json:"timeout_per_n,omitempty"`  // defaults to 5s
	StrictOrderBy bool            `json:"strict_order_by,omitempty"`
	StaticOnly    bool            `json:"static_only,omitempty"` // inspect without running Z3
	Z3Binary      string          `json:"z3_binary,omitempty"`   // defaults to "z3"
}

// BoundTiming records solver performance at a single cardinality bound.
type BoundTiming struct {
	Bound     int    `json:"bound"`
	Status    string `json:"status"`
	ElapsedMS int64  `json:"elapsed_ms"`
}

// Result is the structured, LLM-optimized output returned by Check.
type Result struct {
	Verdict             Verdict             `json:"verdict"`
	NextAction          NextAction          `json:"next_action"`
	Summary             string              `json:"summary"`
	Dialect             dialect.Dialect     `json:"dialect"`
	Semantics           string              `json:"semantics,omitempty"` // "bag" or "list"
	Method              string              `json:"method"`              // "static", "canonical_ir", "bounded_smt"
	VerifiedBound       int                 `json:"verified_bound"`
	RequestedBound      int                 `json:"requested_bound"`
	RecommendedMinBound int                 `json:"recommended_min_bound,omitempty"`
	Counterexample      *smt.Counterexample `json:"counterexample,omitempty"`
	BlockingIssues      []frontend.Issue    `json:"blocking_issues,omitempty"`
	Caveats             []frontend.Issue    `json:"caveats,omitempty"`
	Bounds              []BoundTiming       `json:"bounds,omitempty"`
	TotalElapsedMS      int64               `json:"total_elapsed_ms"`
}
