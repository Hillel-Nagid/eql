package checker

import (
	"context"
	"fmt"
	"strings"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
	"eql/pkg/ir"
	"eql/pkg/schema"
	"eql/pkg/smt"
)

// FamilyRequest verifies a set of specialized alternatives to Q1. Original
// is an alias for Q1; Q2 and bindings are specified on individual variants.
type FamilyRequest struct {
	Request
	Original string    `json:"original,omitempty"`
	Variants []Variant `json:"variants"`
}

type Variant struct {
	Name     string            `json:"name"`
	SQL      string            `json:"sql"`
	When     Condition         `json:"when"`
	Bindings map[string]string `json:"bindings,omitempty"`
}

type VariantResult struct {
	Name     string            `json:"name"`
	When     Condition         `json:"when"`
	Bindings map[string]string `json:"bindings,omitempty"`
	Result   Result            `json:"result"`
}

// DispatchCheck.Status is the solver result for the existence of a violation.
type DispatchCheck struct {
	Status  smt.Status     `json:"status"`
	Proven  bool           `json:"proven"`
	Witness map[string]any `json:"witness,omitempty"`
	Error   string         `json:"error,omitempty"`
}

type FamilyResult struct {
	Verdict           Verdict            `json:"verdict"`
	SafeToAutoAccept  bool               `json:"safe_to_auto_accept"`
	Scope             string             `json:"scope"`
	NextAction        NextAction         `json:"next_action"`
	Summary           string             `json:"summary"`
	Coverage          DispatchCheck      `json:"coverage"`
	Disjointness      DispatchCheck      `json:"disjointness"`
	Variants          []VariantResult    `json:"variants,omitempty"`
	ArrayBounds       map[string]int     `json:"array_bounds,omitempty"`
	ParameterContract *ParameterContract `json:"parameter_contract,omitempty"`
	BlockingIssues    []frontend.Issue   `json:"blocking_issues,omitempty"`
}

// CheckFamily requires exactly one active variant on every legal input and
// verifies each alternative against the original under its own activation.
func CheckFamily(ctx context.Context, req FamilyRequest) FamilyResult {
	out := FamilyResult{
		Verdict: VerdictInvalidQuery, NextAction: ActionFixQueryOrSchema, Scope: "family",
		ParameterContract: req.ParameterContract,
		Coverage:          DispatchCheck{Status: smt.StatusUnknown}, Disjointness: DispatchCheck{Status: smt.StatusUnknown},
	}
	if req.Dialect == "" {
		req.Dialect = dialect.Postgres
	}
	if req.TimeoutPerN <= 0 {
		req.TimeoutPerN = DefaultTimeoutPerN
	}
	if req.Original != "" {
		if req.Q1 != "" && req.Q1 != req.Original {
			out.Summary = "Provide only one original query (original or q1)."
			return out
		}
		req.Q1 = req.Original
	}
	if len(req.Variants) == 0 || req.Q2 != "" || len(req.Bindings) != 0 {
		out.Summary = "A family requires variants with their own SQL and bindings, not a top-level q2 or bindings."
		return out
	}
	s, issues := resolveSchema(req.Dialect, req.Schema, req.DDL)
	if len(issues) != 0 {
		out.Summary, out.BlockingIssues = issues[0].Message, issues
		return out
	}
	source := frontend.AnalyzeSingleWithOptions(req.Dialect, "q1", req.Q1, s, frontend.AnalyzeOptions{
		SymbolicNow: req.SymbolicNow, TimeZone: req.TimeZone,
	})
	if source.HasBlocking() || source.IR == nil {
		out.Summary = "Cannot analyze original query."
		for _, issue := range source.Issues {
			if issue.Severity == frontend.SeverityBlocking {
				out.BlockingIssues = append(out.BlockingIssues, issue)
			}
		}
		if hasUnsupportedOnly(out.BlockingIssues) {
			out.Verdict, out.NextAction = VerdictUnsupported, ActionFallbackDBTest
		}
		return out
	}
	var domain smt.ParameterDomain
	var base Result
	if err := bindParameters(req.Request, &domain, &base)(frontend.InferParams(source.IR), nil); err != nil {
		out.Summary = err.Error()
		return out
	}
	out.ArrayBounds = base.ArrayBounds
	seen := make(map[string]bool)
	var count ir.Expr = &ir.Literal{Type: schema.TypeInt}
	for _, v := range req.Variants {
		name := strings.TrimSpace(v.Name)
		if name == "" || seen[name] || strings.TrimSpace(v.SQL) == "" {
			out.Summary = "Each variant requires a unique nonempty name and SQL."
			return out
		}
		seen[name] = true
		pred, err := v.When.compile(&domain)
		if err != nil {
			out.Summary = fmt.Sprintf("Variant %q: %v", name, err)
			return out
		}
		// SQL UNKNOWN, like FALSE, does not activate a branch. Counting avoids
		// quadratic pairwise overlap tests and catches NULL coverage holes.
		indicator := &ir.CaseExpr{
			Whens: []ir.CaseWhen{{Cond: pred, Result: &ir.Literal{Type: schema.TypeInt, IntVal: 1}}},
			Else:  &ir.Literal{Type: schema.TypeInt}, Type: schema.TypeInt,
		}
		count = &ir.BinaryExpr{Op: ir.BinAdd, Left: count, Right: indicator, Type: schema.TypeInt}
	}
	if !checkDomain(ctx, req.Request, &domain, &base) {
		out.Summary, out.BlockingIssues = base.Summary, base.BlockingIssues
		out.Verdict, out.NextAction = base.Verdict, base.NextAction
		return out
	}
	eng := smt.NewEngine(req.Z3Binary)
	check := func(op ir.BinaryOp, n int64) DispatchCheck {
		test := domain
		test.Predicates = append(test.Predicates, comparison(op, count, &ir.Literal{Type: schema.TypeInt, IntVal: n}))
		res, err := eng.CheckParameters(ctx, parameterRequest(req.Request, &test), req.StaticOnly)
		if err != nil {
			return DispatchCheck{Status: smt.StatusError, Error: err.Error()}
		}
		result := DispatchCheck{Status: res.Status, Proven: res.Status == smt.StatusUnsat, Error: res.ErrMsg}
		if res.Counterexample != nil {
			result.Witness = res.Counterexample.Params
		}
		return result
	}
	out.Coverage = check(ir.BinEq, 0)
	out.Disjointness = check(ir.BinGt, 1)
	if out.Coverage.Status == smt.StatusSat || out.Disjointness.Status == smt.StatusSat {
		out.Summary = "Activation conditions do not select exactly one variant for every legal input."
		return out
	}
	if !req.StaticOnly && (!out.Coverage.Proven || !out.Disjointness.Proven) {
		out.Verdict, out.NextAction = VerdictUnknown, ActionRetryOrFallback
		out.Summary = "Could not prove coverage and disjointness of activation conditions."
		return out
	}

	out.Verdict, out.NextAction = VerdictEquivalentBounded, NextAction("differential_test")
	out.Summary = "The variants partition the modeled inputs and match the original within the reported bounds."
	if req.StaticOnly {
		out.Verdict, out.NextAction = VerdictUnknown, NextAction("check")
		out.Summary = "Static analysis only: dispatch and SQL equivalence have not been verified."
	}
	for _, v := range req.Variants {
		branch := req.Request
		branch.Q2, branch.Bindings, branch.activation = v.SQL, v.Bindings, &v.When
		result := Check(ctx, branch)
		out.Variants = append(out.Variants, VariantResult{Name: v.Name, When: v.When, Bindings: v.Bindings, Result: result})
		if result.Verdict == VerdictEquivalent || result.Verdict == VerdictEquivalentBounded {
			continue
		}
		if out.Verdict == VerdictEquivalentBounded || out.Verdict == VerdictUnknown || result.Verdict == VerdictNotEquivalent {
			out.Verdict, out.NextAction = result.Verdict, result.NextAction
			out.Summary = fmt.Sprintf("Variant %q: %s", v.Name, result.Summary)
		}
	}
	return out
}
