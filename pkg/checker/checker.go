package checker

import (
	"context"
	"fmt"
	"slices"
	"strings"
	"time"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
	"eql/pkg/schema"
	"eql/pkg/smt"
	"eql/pkg/validator"
)

const (
	DefaultMaxBound       = 3
	DefaultAutoBoundCap   = 6
	DefaultMaxCEGARRounds = 3
	DefaultTimeoutPerN    = 5 * time.Second
)

// Check executes the complete static + incremental bounded VeriEQL verification pipeline.
func Check(ctx context.Context, req Request) (res Result) {
	if req.RecursionBound != 0 {
		return CheckRecursive(ctx, req, req.RecursionBound)
	}
	start := time.Now()
	defer func() {
		checkCardinality(ctx, req, &res)
		res.assess("query")
		res.TotalElapsedMS = time.Since(start).Milliseconds()
	}()

	if req.MaxBound <= 0 {
		req.MaxBound = DefaultMaxBound
	}
	if req.AutoBoundCap <= 0 {
		req.AutoBoundCap = DefaultAutoBoundCap
	}
	if req.MaxCEGARRounds <= 0 {
		req.MaxCEGARRounds = DefaultMaxCEGARRounds
	}
	if req.TimeoutPerN <= 0 {
		req.TimeoutPerN = DefaultTimeoutPerN
	}
	if req.Dialect == "" {
		req.Dialect = dialect.Postgres
	}

	res = Result{
		Dialect:        req.Dialect,
		RequestedBound: req.MaxBound,
		EffectiveBound: req.MaxBound,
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
		// Do not mutate shared catalog snapshots when checking many candidates.
		cp := cloneSchema(s)
		if err := cp.Normalize(); err != nil {
			res.Verdict, res.NextAction = VerdictInvalidQuery, ActionFixQueryOrSchema
			res.Summary = "Invalid schema: " + err.Error()
			res.BlockingIssues = []frontend.Issue{{Code: frontend.CodeMissingSchema, Category: frontend.CategorySchema, Severity: frontend.SeverityBlocking, Query: "schema", Message: res.Summary}}
			return res
		}
		s = cp
	}
	if s != nil && s.Dialect != "" && s.Dialect != req.Dialect {
		return translationFailure(req.Dialect, req.MaxBound, "schema", "DIALECT_MISMATCH", frontend.CategorySchema, "schema dialect does not match the request")
	}
	if req.MaxEncodingCost < 0 || req.ArrayBound < 0 || req.ArrayBound > smt.MaxArrayBound {
		return translationFailure(req.Dialect, req.MaxBound, "pair", "INVALID_BOUNDS", frontend.CategorySemantics, "invalid max_encoding_cost or array_bound")
	}
	if s != nil {
		if err := smt.ValidateTableBounds(s, req.TableBounds); err != nil {
			return translationFailure(req.Dialect, req.MaxBound, "schema", "INVALID_BOUNDS", frontend.CategorySchema, err.Error())
		}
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
	var params smt.ParameterDomain
	pa := frontend.AnalyzePair(req.Dialect, req.Q1, req.Q2, s, frontend.AnalyzeOptions{
		MaxBound:       req.MaxBound,
		StrictOrderBy:  req.StrictOrderBy,
		SymbolicNow:    req.SymbolicNow,
		TimeZone:       req.TimeZone,
		BindParameters: bindParameters(req, &params, &res),
	})
	res.RecommendedMinBound = pa.RecommendedMinBound
	if req.StaticOnly || req.ApplicationContract != nil {
		res.Inspection = inspectPair(pa, s)
	}
	if req.ApplicationContract != nil {
		res.ApplicationStatus = "inconclusive"
		if res.Inspection.Original != nil && res.Inspection.Candidate != nil {
			res.ContractDifferences = req.ApplicationContract.differences(res.Inspection.Original, res.Inspection.Candidate)
			if len(res.ContractDifferences) > 0 {
				res.ApplicationStatus = "changed"
				res.Verdict, res.NextAction = VerdictInvalidQuery, ActionFixQueryOrSchema
				res.Summary = "Application contract mismatch: " + strings.Join(res.ContractDifferences, "; ")
				res.BlockingIssues = []frontend.Issue{{Code: "APPLICATION_CONTRACT_MISMATCH", Severity: frontend.SeverityBlocking, Category: frontend.CategorySemantics, Query: "pair", Message: res.Summary}}
				return res
			}
			res.ApplicationStatus = "preserved"
		}
	}

	// 2b. Adaptive cardinality bound (AutoBound): raise effective bound to cover LIMIT/HAVING/window thresholds.
	effectiveBound := req.MaxBound
	if req.AutoBound && pa.RecommendedMinBound > effectiveBound {
		target := pa.RecommendedMinBound
		if target > req.AutoBoundCap {
			target = req.AutoBoundCap
		}
		if target > effectiveBound {
			effectiveBound = target
			res.EffectiveBound = effectiveBound
			res.AutoBumpedBound = true
		}
	}

	for _, cav := range pa.Caveats() {
		// Suppress small-scope warning if AutoBound raised effectiveBound to satisfy RecommendedMinBound.
		if cav.Code == frontend.CodeSmallScopeThreshold && effectiveBound >= pa.RecommendedMinBound {
			continue
		}
		res.Caveats = append(res.Caveats, cav)
	}
	if res.AutoBumpedBound {
		res.Caveats = append(res.Caveats, frontend.Issue{
			Code:     frontend.CodeAutoBoundApplied,
			Severity: frontend.SeverityInfo,
			Category: frontend.CategoryLimitation,
			Query:    "pair",
			Feature:  "AUTO_BOUND",
			Message: fmt.Sprintf("automatically raised verification bound from N=%d to N=%d (recommended=%d, cap=%d) to cover query cardinality thresholds",
				req.MaxBound, effectiveBound, pa.RecommendedMinBound, req.AutoBoundCap),
		})
	}

	if pa.UseListSemantics {
		res.Semantics = "list"
	} else {
		res.Semantics = "bag"
	}

	blocking := pa.BlockingIssues()
	if !pa.CanVerify() {
		if len(blocking) == 0 {
			blocking = append(blocking, frontend.Issue{Code: frontend.CodeUnsupportedExpr, Severity: frontend.SeverityBlocking, Category: frontend.CategoryUnsupported, Query: "pair", Message: "incomplete relational lowering"})
		}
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

	if !checkDomain(ctx, req, &params, &res) {
		res.TotalElapsedMS = time.Since(start).Milliseconds()
		return res
	}
	verify := smt.VerifyRequest{
		Dialect: req.Dialect, Schema: s, Q1: pa.Q1.IR, Q2: pa.Q2.IR,
		Bound: effectiveBound, TableBounds: req.TableBounds, MaxEncodingCost: req.MaxEncodingCost,
		Parameters: &params, ArrayBound: req.ArrayBound, UseListSemantics: pa.UseListSemantics,
		StrictNumeric: req.StrictNumeric, CheckOverflow: req.CheckOverflow, Timeout: req.TimeoutPerN,
	}
	if res.Inspection != nil {
		res.Inspection.EstimatedCost, _ = smt.EstimateEncodingCost(verify)
	}

	// 3. Canonical structural identity fast-path (unbounded equivalence without Z3).
	if pa.StructurallyIdentical && (len(res.Caveats) == 0 || req.Q1 == req.Q2) && !(req.StaticOnly && (req.ParameterContract != nil || req.activation != nil)) {
		res.Verdict = VerdictEquivalent
		res.NextAction = ActionBenchmark
		res.Method = "canonical_ir"
		res.VerifiedBound = effectiveBound
		res.Summary = "Queries are structurally identical after canonical IR lowering (provably equivalent for all cardinalities)."
		res.TotalElapsedMS = time.Since(start).Milliseconds()
		return res
	}

	// Optional static-only precheck mode.
	if req.StaticOnly {
		res.Verdict = VerdictUnknown
		res.NextAction = ActionCheck
		res.Summary = fmt.Sprintf("Static pre-check passed (%s semantics); SMT verification skipped (static_only=true).", res.Semantics)
		res.TotalElapsedMS = time.Since(start).Milliseconds()
		return res
	}

	// 4. Optional live-DB counterexample validator (Stage 3 CEGAR + delta-minimization).
	liveVal := req.LiveValidator
	if liveVal == nil && req.ValidateDSN != "" {
		liveVal = validator.NewSQLValidator(req.ValidateDSN)
	}

	// 5. Incremental bounded SMT verification: N = 1 .. effectiveBound.
	res.Method = "bounded_smt"
	eng := req.engine
	if eng == nil {
		eng = smt.NewEngine(req.Z3Binary)
	}
	if len(req.TableBounds) > 0 {
		res.TableBounds = make(map[string]int)
		for name, cap := range req.TableBounds {
			res.TableBounds[strings.ToLower(name)] = min(cap, effectiveBound)
		}
	}
	for name := range res.ArrayBounds {
		if p, ok := params.Inputs[name]; !ok || p.MaxLength == nil {
			res.require("BOUNDED_ARRAY_LENGTH")
		}
	}

	for bound := 1; bound <= effectiveBound; bound++ {
		var excluded []smt.ExcludedDB
		cegarRounds := 0

		for {
			verify.Bound, verify.ExcludedModels = bound, excluded
			out := eng.VerifyAtBound(ctx, verify)
			res.Bounds = append(res.Bounds, BoundTiming{
				Bound:        bound,
				Status:       string(out.Status),
				ElapsedMS:    out.Elapsed.Milliseconds(),
				EncodingCost: out.EncodingCost,
				ProofScope:   out.ProofScope,
			})

			switch out.Status {
			case smt.StatusUnsat:
				if len(excluded) > 0 {
					// A live result verifies one concrete execution, not every
					// interpretation of a lossy encoding of that execution.
					res.Verdict, res.NextAction = VerdictUnknown, ActionDifferentialTest
					res.Summary = "No further witness after live refinement; excluded inputs prevent a formal proof."
					res.require("REFINED_SEARCH_ONLY")
					return res
				}
				res.VerifiedBound = bound
				goto nextBound

			case smt.StatusSat:
				ce := out.Counterexample
				if ce != nil {
					ce.Bindings = req.Bindings
				}
				if liveVal != nil && ce != nil {
					vOut, vErr := validator.ValidateCandidate(ctx, liveVal, req.Dialect, req.DDL, s, req.Q1, req.Q2, ce, pa.UseListSemantics)
					if vErr != nil || vOut.Inconclusive {
						ce.LiveStatus = "inconclusive"
						res.Verdict, res.NextAction = VerdictUnknown, ActionDifferentialTest
						res.Summary = "Live validation could not establish a difference."
						if vErr != nil {
							res.Summary += " " + vErr.Error()
						}
						res.Caveats = append(res.Caveats, frontend.Issue{
							Code:     "LIVE_VALIDATION_ERROR",
							Severity: frontend.SeverityCaveat,
							Category: frontend.CategoryLimitation,
							Query:    "pair",
							Feature:  "LIVE_VALIDATOR",
							Message:  res.Summary,
						})
						AttachExplanation(ce, req, s)
						res.Counterexample = ce
						return res
					} else if vOut.Confirmed {
						ce.LiveVerified = true
						ce.LiveStatus = "confirmed"
						ce.Q1Result.Rows, ce.Q2Result.Rows = vOut.Q1Rows, vOut.Q2Rows
						ce.Q1Error, ce.Q2Error = vOut.Q1Err, vOut.Q2Err
						ce.Q1Overflow, ce.Q2Overflow = false, false
						if vOut.DiffReason != "" {
							ce.DiffSummary = vOut.DiffReason
						}
						if req.MinimizeCounterexample {
							if minCE, changed, mErr := validator.Minimize(ctx, liveVal, req.Dialect, req.DDL, s, req.Q1, req.Q2, ce, pa.UseListSemantics); mErr == nil && changed {
								ce = minCE
							}
						}
					} else {
						// Spurious SMT counterexample: exclude concrete base-table model and re-solve (CEGAR).
						res.CEGARFilteredCount++
						cegarRounds++
						if cegarRounds < req.MaxCEGARRounds {
							excluded = append(excluded, smt.ExcludedDB{Tables: ce.Tables, Params: ce.Params})
							continue
						}
						res.Caveats = append(res.Caveats, frontend.Issue{
							Code:     "CEGAR_SPURIOUS_EXHAUSTED",
							Severity: frontend.SeverityCaveat,
							Category: frontend.CategoryLimitation,
							Query:    "pair",
							Feature:  "LIVE_VALIDATOR",
							Message:  fmt.Sprintf("exhausted %d CEGAR refinement round(s) filtering spurious SMT counterexamples at bound N=%d (%s); equivalence at N=%d is NOT proven", cegarRounds, bound, vOut.DiffReason, bound),
							Hint:     "add missing schema/CHECK constraints or increase --cegar-rounds, or verify via differential DB testing",
						})
						res.Verdict = VerdictUnknown
						res.NextAction = ActionRetryOrFallback
						res.Summary = fmt.Sprintf("CEGAR refinement exhausted at bound N=%d after filtering %d spurious counterexample(s) (verified up to N=%d).",
							bound, cegarRounds, res.VerifiedBound)
						res.TotalElapsedMS = time.Since(start).Milliseconds()
						return res
					}
				}

				res.Verdict = VerdictNotEquivalent
				res.NextAction = ActionFixFromCounterex
				AttachExplanation(ce, req, s)
				res.Counterexample = ce
				diff := "outputs differ"
				if ce != nil && ce.DiffSummary != "" {
					diff = ce.DiffSummary
				}
				verifiedTag := ""
				if ce != nil && ce.LiveVerified {
					verifiedTag = ", live-DB confirmed"
					if ce.Minimized {
						verifiedTag += " & minimized"
					}
				}
				res.Summary = fmt.Sprintf("Not equivalent under %s semantics (counterexample at bound N=%d%s): %s.", res.Semantics, bound, verifiedTag, diff)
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
	nextBound:
	}

	res.Verdict = VerdictEquivalentBounded
	res.NextAction = ActionBenchmark
	res.Summary = fmt.Sprintf("No difference in the %s model with 0..%d rows per table under %s semantics.",
		req.Dialect, effectiveBound, res.Semantics)
	if len(res.TableBounds) > 0 {
		res.Summary += fmt.Sprintf(" Table caps: %v.", res.TableBounds)
	}
	if res.CEGARFilteredCount > 0 {
		res.Summary += fmt.Sprintf(" (%d spurious SMT model(s) filtered by live DB.)", res.CEGARFilteredCount)
	}
	if len(res.Caveats) > 0 {
		res.Summary += fmt.Sprintf(" (%d caveat(s) noted.)", len(res.Caveats))
	}
	res.TotalElapsedMS = time.Since(start).Milliseconds()
	return res
}

func cloneSchema(s *schema.Schema) *schema.Schema {
	cp := &schema.Schema{Dialect: s.Dialect, Namespace: s.Namespace, Tables: slices.Clone(s.Tables), Constraints: slices.Clone(s.Constraints)}
	for i := range cp.Tables {
		cp.Tables[i].Columns = slices.Clone(cp.Tables[i].Columns)
	}
	for i := range cp.Constraints {
		c := &cp.Constraints[i]
		c.Columns, c.RefColumns = slices.Clone(c.Columns), slices.Clone(c.RefColumns)
	}
	return cp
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
