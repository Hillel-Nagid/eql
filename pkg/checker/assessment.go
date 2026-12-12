package checker

import (
	"slices"
	"strings"

	"eql/pkg/frontend"
	"eql/pkg/schema"
)

// Assessment separates logical evidence from the next step for an optimizer.
// A SQL check never establishes application or performance safety by itself.
type Assessment struct {
	Equivalence         string   `json:"equivalence"`
	ModelingFidelity    string   `json:"modeling_fidelity"`
	Coverage            string   `json:"coverage"`
	Scope               string   `json:"scope"`
	CounterexampleState string   `json:"counterexample_status"`
	ApplicationStatus   string   `json:"application_contract"`
	BlockingAssumptions []string `json:"blocking_assumptions,omitempty"`
	SafeToAutoAccept    bool     `json:"safe_to_auto_accept"`
}

// Inspection is available even if one of the two frontends rejected the query.
type Inspection struct {
	Q1            frontend.QueryProfile `json:"q1"`
	Q2            frontend.QueryProfile `json:"q2"`
	Constraints   []schema.Constraint   `json:"referenced_constraints,omitempty"`
	Original      *Signature            `json:"original,omitempty"`
	Candidate     *Signature            `json:"candidate,omitempty"`
	EstimatedCost int64                 `json:"estimated_encoding_cost,omitempty"`
}

func inspectPair(pa *frontend.PairAnalysis, s *schema.Schema) *Inspection {
	i := &Inspection{}
	if pa.Q1 != nil {
		i.Q1 = pa.Q1.Profile
		i.Original = signature(pa.Q1)
	}
	if pa.Q2 != nil {
		i.Q2 = pa.Q2.Profile
		i.Candidate = signature(pa.Q2)
	}
	if s != nil {
		for _, c := range s.Constraints {
			if slices.Contains(i.Q1.TablesReferenced, strings.ToLower(c.Table)) ||
				slices.Contains(i.Q2.TablesReferenced, strings.ToLower(c.Table)) {
				i.Constraints = append(i.Constraints, c)
			}
		}
	}
	return i
}

func (r *Result) require(reason string) {
	if !slices.Contains(r.BlockingAssumptions, reason) {
		r.BlockingAssumptions = append(r.BlockingAssumptions, reason)
	}
}

func (r *Result) assess(scope string) {
	r.Scope = scope
	r.SafeToAutoAccept = false
	r.Equivalence, r.Coverage = "inconclusive", "incomplete"
	r.ModelingFidelity, r.CounterexampleState = "unchecked", "none"
	if r.ApplicationStatus == "" {
		r.ApplicationStatus = "unchecked"
	}
	switch r.Verdict {
	case VerdictEquivalent:
		r.Equivalence, r.Coverage = "proven", "unbounded"
	case VerdictEquivalentBounded:
		r.Equivalence, r.Coverage = "bounded", "bounded"
		if slices.Contains(r.BlockingAssumptions, "INSUFFICIENT_ARRAY_BOUND") {
			r.Coverage = "insufficient"
		}
		for _, cap := range r.TableBounds {
			if cap < r.EffectiveBound {
				r.require("REDUCED_TABLE_BOUND")
			}
			if cap < r.RecommendedMinBound {
				r.Coverage = "insufficient"
			}
		}
		if r.VerifiedBound < r.RecommendedMinBound {
			r.Coverage = "insufficient"
			r.require(string(frontend.CodeSmallScopeThreshold))
		}
	case VerdictNotEquivalent:
		r.Equivalence, r.Coverage = "refuted", "witness"
	}
	if r.Counterexample != nil {
		r.CounterexampleState = "symbolic"
		if r.Counterexample.LiveVerified {
			r.CounterexampleState = "confirmed"
		} else if r.Counterexample.LiveStatus != "" {
			r.CounterexampleState = "inconclusive"
		}
	}
	if r.Method != "" && r.Method != "static" {
		r.ModelingFidelity = "exact"
	}
	for _, issue := range r.Caveats {
		if issue.Severity == frontend.SeverityInfo {
			continue
		}
		switch issue.Code {
		case frontend.CodeSmallScopeThreshold:
			if r.Verdict == VerdictEquivalent {
				continue
			}
		case frontend.CodeMissingConstraints, frontend.CodeUninterpretedFunction:
			if r.ModelingFidelity == "exact" {
				r.ModelingFidelity = "conservative_abstraction"
			}
		default:
			r.ModelingFidelity = "approximate"
		}
		r.require(string(issue.Code))
	}
	if scope == "fragment" {
		r.Coverage = "partial"
		r.require("FRAGMENT_ONLY")
	}
	if r.ApplicationStatus == "changed" {
		r.NextAction = ActionFixQueryOrSchema
	} else if r.ApplicationStatus == "inconclusive" {
		r.NextAction = ActionManualReview
	} else if r.Verdict == VerdictEquivalent || r.Verdict == VerdictEquivalentBounded {
		r.NextAction = ActionBenchmark
		if len(r.BlockingAssumptions) > 0 || scope == "batch" {
			r.NextAction = ActionDifferentialTest
		}
		if scope == "fragment" {
			r.NextAction = ActionCheck
		}
	} else if r.Verdict == VerdictNotEquivalent && r.CounterexampleState != "confirmed" &&
		(r.ModelingFidelity != "exact" || r.CounterexampleState == "inconclusive") {
		r.NextAction = ActionDifferentialTest
	}
}
