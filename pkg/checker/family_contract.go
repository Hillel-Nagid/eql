package checker

import (
	"context"
	"fmt"
	"maps"
	"slices"
	"strings"

	"eql/pkg/frontend"
	"eql/pkg/ir"
	"eql/pkg/schema"
	"eql/pkg/smt"
)

// ParameterContract describes admissible inputs to the original query.
// Unspecified properties retain their original SQL/macro semantics.
type ParameterContract struct {
	Parameters    map[string]ParameterSpec `json:"parameters,omitempty"`
	Relationships []Condition              `json:"relationships,omitempty"`
}

type ParameterSpec struct {
	Type            string `json:"type,omitempty"`
	Nullable        *bool  `json:"nullable,omitempty"`
	Min             any    `json:"min,omitempty"`
	Max             any    `json:"max,omitempty"`
	Enum            []any  `json:"enum,omitempty"`
	MinLength       int    `json:"min_length,omitempty"`
	MaxLength       *int   `json:"max_length,omitempty"`
	ElementNullable *bool  `json:"element_nullable,omitempty"`
}

func paramName(s string) string {
	return strings.ToLower(strings.TrimPrefix(strings.TrimSpace(s), ":"))
}

func bindParameters(req Request, domain *smt.ParameterDomain, result *Result) frontend.ParameterBinder {
	return func(source, rewrite map[string]*frontend.ParameterInput) error {
		if err := buildDomain(req, source, domain); err != nil {
			return err
		}
		result.ParameterContract = req.ParameterContract
		bound := req.ArrayBound
		if bound == 0 {
			bound = smt.DefaultArrayBound
		}
		for name, p := range domain.Inputs {
			if p.IsArray {
				if result.ArrayBounds == nil {
					result.ArrayBounds = make(map[string]int)
				}
				result.ArrayBounds[name] = bound
				if p.MaxLength != nil {
					result.ArrayBounds[name] = *p.MaxLength
				}
			}
		}
		seen := make(map[string]bool)
		for local, target := range req.Bindings {
			name := paramName(local)
			if rewrite[name] == nil || seen[name] {
				return fmt.Errorf("unknown or duplicated rewrite placeholder %q", local)
			}
			seen[name] = true
			if source[paramName(target)] == nil {
				return fmt.Errorf("unknown source parameter %q", target)
			}
			rewrite[name].Name = paramName(target)
		}
		checkLength := func(p *frontend.ParameterInput) {
			if p.IsArray && domain.Inputs[p.Name].MaxLength == nil && p.RecommendedArrayBound > int64(bound) {
				result.require("INSUFFICIENT_ARRAY_BOUND")
			}
		}
		for _, p := range source {
			checkLength(p)
		}
		for _, p := range rewrite {
			checkLength(p)
			original := source[p.Name]
			if original == nil {
				if req.activation != nil || req.ParameterContract != nil || len(req.Bindings) > 0 {
					return fmt.Errorf("rewrite parameter %q has no source binding", p.Name)
				}
				if p.IsArray {
					if result.ArrayBounds == nil {
						result.ArrayBounds = make(map[string]int)
					}
					result.ArrayBounds[p.Name] = bound
				}
				continue
			}
			if p.Type != schema.TypeUnknown && original.Type != p.Type && (req.activation != nil || req.ParameterContract != nil || len(req.Bindings) > 0) {
				return fmt.Errorf("parameter %q has incompatible source and rewrite types (%s and %s)", p.Name, original.Type, p.Type)
			}
		}
		return nil
	}
}

func buildDomain(req Request, source map[string]*frontend.ParameterInput, d *smt.ParameterDomain) error {
	d.Inputs = make(map[string]smt.Parameter, len(source))
	specs := make(map[string]ParameterSpec)
	if req.ParameterContract != nil {
		for name, spec := range req.ParameterContract.Parameters {
			key := paramName(name)
			if _, exists := specs[key]; exists || source[key] == nil {
				return fmt.Errorf("unknown or duplicated source parameter %q", name)
			}
			specs[key] = spec
		}
	}
	for _, name := range slices.Sorted(maps.Keys(source)) {
		p := source[name]
		spec := specs[name]
		if spec.Type != "" {
			raw := strings.TrimSpace(spec.Type)
			if strings.HasSuffix(raw, "[]") {
				if !p.IsArray {
					return fmt.Errorf("parameter %q is not an array", name)
				}
				raw = strings.TrimSuffix(raw, "[]")
			}
			t := schema.NormalizeSQLType(raw)
			if t == schema.TypeUnknown || p.Type != schema.TypeUnknown && p.Type != t {
				return fmt.Errorf("invalid type %q for parameter %q (inferred %s)", spec.Type, name, p.Type)
			}
			p.Type = t
			p.BitWidth, p.Precision, p.Scale = schema.ParseNumericSpec(raw)
			p.Unsigned = strings.HasSuffix(strings.ToUpper(raw), " UNSIGNED")
		}
		if p.Type == schema.TypeUnknown {
			p.Type = schema.TypeInt
		}
		if spec.Nullable != nil {
			p.Nullable = *spec.Nullable
		}
		if p.IsArray && (spec.Min != nil || spec.Max != nil || spec.Enum != nil) {
			return fmt.Errorf("%s: use length constraints on arrays", name)
		}
		if !p.IsArray && (spec.MinLength != 0 || spec.MaxLength != nil || spec.ElementNullable != nil) {
			return fmt.Errorf("%s: length and element constraints require an array", name)
		}
		d.Inputs[name] = smt.Parameter{
			ParamRef: p.ParamRef, ExplicitType: spec.Type != "", MinLength: spec.MinLength, MaxLength: spec.MaxLength,
			NonNullElements: spec.ElementNullable != nil && !*spec.ElementNullable,
		}
		var constraints []ir.Expr
		if p.LimitOrOffset {
			constraints = append(constraints, comparison(ir.BinGte, &p.ParamRef, &ir.Literal{Type: schema.TypeInt}))
		}
		for _, bound := range []struct {
			op    ir.BinaryOp
			value any
		}{{ir.BinGte, spec.Min}, {ir.BinLte, spec.Max}} {
			if bound.value == nil {
				continue
			}
			expr, err := (Condition{Param: name, Op: string(bound.op), Value: bound.value}).compile(d)
			if err != nil {
				return err
			}
			constraints = append(constraints, expr)
		}
		if spec.Enum != nil {
			if len(spec.Enum) == 0 {
				return fmt.Errorf("%s: enum cannot be empty", name)
			}
			var options []ir.Expr
			for _, value := range spec.Enum {
				expr, err := (Condition{Param: name, Op: "=", Value: value}).compile(d)
				if err != nil {
					return err
				}
				options = append(options, expr)
			}
			constraints = append(constraints, combine(ir.BinOr, options))
		}
		// Ranges and enum constrain non-NULL values only. NULL is governed
		// separately by Nullable, including for optional filters.
		if len(constraints) > 0 {
			d.Predicates = append(d.Predicates, comparison(ir.BinOr, unary(ir.UnaryIsNull, &p.ParamRef), combine(ir.BinAnd, constraints)))
		}
	}
	if req.ParameterContract != nil {
		for _, rel := range req.ParameterContract.Relationships {
			expr, err := rel.compile(d)
			if err != nil {
				return err
			}
			d.Predicates = append(d.Predicates, expr)
		}
	}
	if req.activation != nil {
		expr, err := req.activation.compile(d)
		if err != nil {
			return err
		}
		d.Predicates = append(d.Predicates, expr)
	}
	return nil
}

func parameterRequest(req Request, domain *smt.ParameterDomain) smt.VerifyRequest {
	return smt.VerifyRequest{
		Dialect: req.Dialect, Parameters: domain, ArrayBound: req.ArrayBound,
		CheckOverflow: req.CheckOverflow, StrictNumeric: req.StrictNumeric, Timeout: req.TimeoutPerN,
	}
}

// Reject empty domains before even the identity fast path. Solver errors are
// inconclusive, never evidence that no counterexample exists.
func checkDomain(ctx context.Context, req Request, domain *smt.ParameterDomain, res *Result) bool {
	if req.ParameterContract == nil && req.activation == nil && req.ArrayBound == 0 {
		return true
	}
	out, err := smt.NewEngine(req.Z3Binary).CheckParameters(ctx, parameterRequest(req, domain), req.StaticOnly)
	if err == nil && (out.Status == smt.StatusSat || req.StaticOnly) {
		return true
	}
	if err == nil && out.Status != smt.StatusUnsat {
		res.Verdict, res.NextAction = VerdictUnknown, ActionRetryOrFallback
		res.Summary = "Could not establish parameter feasibility: " + out.ErrMsg
		return false
	}
	res.Verdict, res.NextAction = VerdictInvalidQuery, ActionFixQueryOrSchema
	res.Summary = "Parameter contract or activation has no admissible inputs."
	if err != nil {
		res.Summary = err.Error()
	}
	res.BlockingIssues = []frontend.Issue{{
		Code: "INVALID_PARAMETER_CONTRACT", Severity: frontend.SeverityBlocking,
		Category: frontend.CategorySemantics, Query: "pair", Feature: "PARAMETERS", Message: res.Summary,
	}}
	return false
}
