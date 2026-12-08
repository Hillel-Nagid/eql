package checker

import (
	"context"
	"fmt"
	"time"

	"sqleql/pkg/dialect"
	"sqleql/pkg/frontend"
	"sqleql/pkg/schema"
	"sqleql/pkg/smt"
)

const (
	DefaultMaxBound    = 3
	DefaultTimeoutPerN = 5 * time.Second
)

// Check executes the complete static + incremental bounded VeriEQL verification pipeline.
func Check(ctx context.Context, req Request) Result {
	start := time.Now()

	if req.MaxBound <= 0 {
		req.MaxBound = DefaultMaxBound
	}
	if req.TimeoutPerN <= 0 {
		req.TimeoutPerN = DefaultTimeoutPerN
	}
	if req.Dialect == "" {
		req.Dialect = dialect.Postgres
	}

	res := Result{
		Dialect:        req.Dialect,
		RequestedBound: req.MaxBound,
		Method:         "static",
	}

	// 1. Resolve schema from DDL or structured JSON schema.
	s := req.Schema
	var ddlWarnings []string
	if s == nil && req.DDL != "" {
		var err error
		s, ddlWarnings, err = schema.ParseDDL(req.Dialect, req.DDL)
		if err != nil {
			res.Verdict = VerdictInvalidQuery
			res.NextAction = ActionFixQueryOrSchema
			res.Summary = fmt.Sprintf("Failed to parse %s DDL: %v", req.Dialect, err)
			res.BlockingIssues = []frontend.Issue{{
				Code:     frontend.CodeSyntaxError,
				Severity: frontend.SeverityBlocking,
				Category: frontend.CategorySchema,
				Query:    "schema",
				Feature:  "DDL",
				Message:  err.Error(),
				Hint:     "provide valid CREATE TABLE statements for the target dialect",
			}}
			res.TotalElapsedMS = time.Since(start).Milliseconds()
			return res
		}
	} else if s != nil {
		s.Normalize()
	}

	for _, w := range ddlWarnings {
		res.Caveats = append(res.Caveats, frontend.Issue{
			Code:     frontend.CodeMissingConstraints,
			Severity: frontend.SeverityCaveat,
			Category: frontend.CategoryLimitation,
			Query:    "schema",
			Feature:  "DDL_CONSTRAINT",
			Message:  w,
			Hint:     "unenforced or unvalidated DDL constraints are intentionally not assumed sound by VeriEQL",
		})
	}

	// 2. Static syntax, schema, and VeriEQL limitation verification.
	pa := frontend.AnalyzePair(req.Dialect, req.Q1, req.Q2, s, frontend.AnalyzeOptions{
		MaxBound:      req.MaxBound,
		StrictOrderBy: req.StrictOrderBy,
	})
	res.RecommendedMinBound = pa.RecommendedMinBound
	res.Caveats = append(res.Caveats, pa.Caveats()...)
	if pa.UseListSemantics {
		res.Semantics = "list"
	} else {
		res.Semantics = "bag"
	}

	blocking := pa.BlockingIssues()
	if len(blocking) > 0 {
		res.BlockingIssues = blocking
		if hasUnsupportedOnly(blocking) {
			res.Verdict = VerdictUnsupported
			res.NextAction = ActionFallbackDBTest
			res.Summary = fmt.Sprintf("Query uses SQL feature(s) outside VeriEQL's formal subset: %s", blocking[0].Message)
		} else {
			res.Verdict = VerdictInvalidQuery
			res.NextAction = ActionFixQueryOrSchema
			res.Summary = fmt.Sprintf("Static validation failed: %s", blocking[0].Message)
		}
		res.TotalElapsedMS = time.Since(start).Milliseconds()
		return res
	}

	// 3. Canonical structural identity fast-path (unbounded equivalence without Z3).
	if pa.StructurallyIdentical {
		res.Verdict = VerdictEquivalent
		res.NextAction = ActionAcceptRewrite
		res.Method = "canonical_ir"
		res.VerifiedBound = req.MaxBound
		res.Summary = "Queries are structurally identical after canonical IR lowering (provably equivalent for all cardinalities)."
		res.TotalElapsedMS = time.Since(start).Milliseconds()
		return res
	}

	// Optional static-only precheck mode.
	if req.StaticOnly {
		res.Verdict = VerdictUnknown
		res.NextAction = ActionRetryOrFallback
		res.Summary = fmt.Sprintf("Static pre-check passed (%s semantics); SMT verification skipped (static_only=true).", res.Semantics)
		res.TotalElapsedMS = time.Since(start).Milliseconds()
		return res
	}

	// 4. Incremental bounded SMT verification: N = 1 .. MaxBound.
	res.Method = "bounded_smt"
	eng := smt.NewEngine(req.Z3Binary)

	for bound := 1; bound <= req.MaxBound; bound++ {
		out := eng.VerifyAtBound(ctx, smt.VerifyRequest{
			Dialect:          req.Dialect,
			Schema:           s,
			Q1:               pa.Q1.IR,
			Q2:               pa.Q2.IR,
			Bound:            bound,
			UseListSemantics: pa.UseListSemantics,
			Timeout:          req.TimeoutPerN,
		})
		res.Bounds = append(res.Bounds, BoundTiming{
			Bound:     bound,
			Status:    string(out.Status),
			ElapsedMS: out.Elapsed.Milliseconds(),
		})

		switch out.Status {
		case smt.StatusUnsat:
			res.VerifiedBound = bound
			continue

		case smt.StatusSat:
			res.Verdict = VerdictNotEquivalent
			res.NextAction = ActionFixFromCounterex
			res.Counterexample = out.Counterexample
			diff := "outputs differ"
			if out.Counterexample != nil && out.Counterexample.DiffSummary != "" {
				diff = out.Counterexample.DiffSummary
			}
			res.Summary = fmt.Sprintf("Not equivalent under %s semantics (counterexample at bound N=%d): %s.", res.Semantics, bound, diff)
			res.TotalElapsedMS = time.Since(start).Milliseconds()
			return res

		case smt.StatusTimeout, smt.StatusUnknown, smt.StatusError:
			res.Verdict = VerdictUnknown
			res.NextAction = ActionRetryOrFallback
			reason := out.ErrMsg
			if reason == "" {
				reason = string(out.Status)
			}
			res.Summary = fmt.Sprintf("SMT solver returned %s at bound N=%d (verified up to N=%d): %s.",
				out.Status, bound, res.VerifiedBound, reason)
			res.TotalElapsedMS = time.Since(start).Milliseconds()
			return res
		}
	}

	res.Verdict = VerdictEquivalentBounded
	res.NextAction = ActionAcceptRewrite
	res.Summary = fmt.Sprintf("Equivalent for all valid %s databases with 0..%d rows per table under %s semantics.",
		req.Dialect, req.MaxBound, res.Semantics)
	if len(res.Caveats) > 0 {
		res.Summary += fmt.Sprintf(" (%d caveat(s) noted.)", len(res.Caveats))
	}
	res.TotalElapsedMS = time.Since(start).Milliseconds()
	return res
}

func hasUnsupportedOnly(issues []frontend.Issue) bool {
	if len(issues) == 0 {
		return false
	}
	for _, iss := range issues {
		if iss.Category != frontend.CategoryUnsupported {
			return false
		}
	}
	return true
}
