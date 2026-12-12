package smt

import (
	"context"
	"fmt"
	"maps"
	"slices"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

// Array slots are independent of database rows, including in incremental runs.
const (
	DefaultArrayBound = 3
	MaxArrayBound     = 1024
)

// ParameterDomain is shared by the dispatch proofs and the query solver.
// A predicate restricts the domain to inputs on which it evaluates to TRUE.
type ParameterDomain struct {
	Inputs     map[string]Parameter
	Predicates []ir.Expr
}

type Parameter struct {
	ir.ParamRef
	MinLength       int
	MaxLength       *int
	ExplicitType    bool
	NonNullElements bool
}

// CheckParameters checks a parameter domain without database assumptions.
// SAT returns a concrete input witness; encoding errors are not solver results.
func (eng *Engine) CheckParameters(ctx context.Context, req VerifyRequest, staticOnly bool) (VerifyOutcome, error) {
	e := newEncoder(req)
	if err := e.encodeParameters(); err != nil {
		return VerifyOutcome{}, err
	}
	if e.literalErr != nil {
		return VerifyOutcome{}, e.literalErr
	}
	e.emitStringAxioms()
	if staticOnly {
		return VerifyOutcome{Status: StatusUnknown}, nil
	}
	res := eng.Solver.Solve(ctx, e.sc.Render(e.parameterVars()), req.Timeout)
	out := VerifyOutcome{Status: res.Status, Elapsed: res.Elapsed, ErrMsg: res.ErrMsg}
	if res.Status == StatusSat {
		out.Counterexample = &Counterexample{Params: e.decodeParameters(res.Values)}
	}
	return out, nil
}

func (e *encoder) encodeParameters() error {
	if e.req.ArrayBound < 0 || e.req.ArrayBound > MaxArrayBound {
		return fmt.Errorf("array_bound must be 0 (default) or 1..%d", MaxArrayBound)
	}
	domain := e.req.Parameters
	if domain == nil {
		return nil
	}
	for _, name := range slices.Sorted(maps.Keys(domain.Inputs)) {
		p := domain.Inputs[name]
		if !p.IsArray {
			e.getOrCreateParam(&p.ParamRef)
			continue
		}
		bound := e.req.ArrayBound
		if bound == 0 {
			bound = DefaultArrayBound
		}
		if p.MaxLength != nil {
			bound = *p.MaxLength
		}
		if p.MinLength < 0 || bound < p.MinLength || bound > MaxArrayBound {
			return fmt.Errorf("%s: require 0 <= min_length <= array bound <= %d", name, MaxArrayBound)
		}
		a := e.getOrCreateArray(name, p.Type, p.Nullable, p.BitWidth)
		if p.MinLength > 0 {
			e.sc.Assert(Or(a.IsNull, Not(a.Elems[p.MinLength-1].Del)))
		}
		for _, el := range a.Elems {
			v := el.Cols[0]
			if p.NonNullElements {
				e.sc.Assert(Not(v.IsNull))
			}
			e.applyTemporalColumnBounds(schema.Column{Type: p.Type}, el.Del, v.IsNull, v.Val)
		}
	}
	// Dispatch and enum membership compare exact application values, not
	// database collation classes.
	e.parameterPredicate = true
	defer func() { e.parameterPredicate = false }()
	for _, pred := range domain.Predicates {
		v, err := e.evalExpr(pred, SymTuple{Del: False})
		if err != nil {
			return err
		}
		if v.Type != schema.TypeBool {
			return fmt.Errorf("expected a boolean parameter condition")
		}
		e.sc.Assert(And(Not(v.IsNull), v.Val))
	}
	return nil
}

func (e *encoder) parameterVars() []string {
	var vars []string
	add := func(t Term) {
		if !isConstTerm(t) {
			vars = append(vars, t.Raw)
		}
	}
	for _, name := range e.paramOrder {
		v := e.params[name]
		add(v.IsNull)
		add(v.Val)
	}
	for _, name := range e.arrayOrder {
		a := e.arrays[name]
		add(a.IsNull)
		for _, el := range a.Elems {
			add(el.Del)
			add(el.Cols[0].IsNull)
			add(el.Cols[0].Val)
		}
	}
	return vars
}

func (e *encoder) decodeParameters(vals map[string]ModelVal) map[string]any {
	if len(e.params)+len(e.arrays) == 0 {
		return nil
	}
	isNull := func(t Term) bool { return t == True || vals[t.Raw].BoolVal }
	decode := func(v SymVal) any {
		if isNull(v.IsNull) {
			return nil
		}
		return e.decodeScalar(vals[v.Val.Raw], v.Type)
	}
	params := make(map[string]any, len(e.params)+len(e.arrays))
	for name, v := range e.params {
		params[name] = decode(v)
	}
	for name, a := range e.arrays {
		if isNull(a.IsNull) {
			params[name] = nil
			continue
		}
		items := make([]any, 0, len(a.Elems))
		for _, el := range a.Elems {
			if !vals[el.Del.Raw].BoolVal {
				items = append(items, decode(el.Cols[0]))
			}
		}
		params[name] = items
	}
	return params
}
