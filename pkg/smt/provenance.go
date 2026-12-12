package smt

import (
	"slices"
	"strings"
)

// RowRef indexes a concrete row in Counterexample.Tables by table and zero-based
// row number. Active base rows form a prefix, so slot indices survive decoding.
type RowRef struct {
	Table string `json:"table"`
	Row   int    `json:"row"`
}

// RowTrace is positive tuple lineage, not a minimal set of causes or cell-level
// data flow. A group uses its actual members; DISTINCT retains its representative.
type RowTrace struct {
	Sources   []RowRef `json:"sources"`
	Operators []string `json:"operators"`
}

// Keep a shared DAG until SAT. In particular, expanding both alternatives of
// every sort comparator into source lists would grow exponentially.
type lineage struct {
	source RowRef
	op     string
	inputs []*lineage
	guard  string // if present, choose inputs[0] on true, inputs[1] on false
}

type rejection struct {
	query                        int
	inputDel, outputDel, unknown string
	why                          *lineage
}

type provenance struct {
	vars       []string
	guards     map[string]string
	rejected   []rejection
	subqueries []*lineage
}

func derive(op string, inputs ...*lineage) *lineage {
	return &lineage{op: op, inputs: inputs}
}

func (p *provenance) finish(op string, input *lineage, mark int) *lineage {
	parents := append([]*lineage{input}, p.subqueries[mark:]...)
	p.subqueries = p.subqueries[:mark]
	return derive(op, parents...)
}

// Observe the actual Boolean choices from this same model. A compound guard
// needs a name for get-value; binding it adds only a definition, no constraint
// on the original variables.
func (e *encoder) observe(t Term) string {
	if t == True || t == False {
		return t.Raw
	}
	p := &e.trace
	if name, ok := p.guards[t.Raw]; ok {
		return name
	}
	if p.guards == nil {
		p.guards = make(map[string]string)
	}
	name := t.Raw
	if strings.HasPrefix(name, "(") {
		name = e.sc.Bind("why", t).Raw
	}
	p.guards[t.Raw] = name
	p.vars = append(p.vars, name)
	return name
}

func (e *encoder) members(op string, rows []SymTuple, member []Term) *lineage {
	group := derive(op)
	active := e.sc.Bind("why_active", e.active)
	for i, row := range rows {
		group.inputs = append(group.inputs, &lineage{
			guard: e.observe(And(active, member[i])), inputs: []*lineage{row.why, nil},
		})
	}
	return group
}

func (e *encoder) intersection(r SymTuple, right []SymTuple) *lineage {
	match := make([]Term, len(right))
	for i, other := range right {
		match[i] = And(Not(other.Del), e.symTupleNullSafeEq(r, other))
	}
	return derive("", r.why, e.members("", right, match))
}

func (e *encoder) recordRejection(why *lineage, inputDel, outputDel, unknown Term) {
	e.trace.rejected = append(e.trace.rejected, rejection{
		query: e.curQuery, why: why, inputDel: e.observe(Or(Not(e.active), inputDel)),
		outputDel: e.observe(outputDel), unknown: e.observe(unknown),
	})
}

func modelTrue(vals map[string]ModelVal, name string) bool {
	return name == "true" || vals[name].BoolVal
}

func (l *lineage) decode(vals map[string]ModelVal) RowTrace {
	out := RowTrace{Sources: []RowRef{}, Operators: []string{}}
	seen := make(map[*lineage]bool)
	var visit func(*lineage)
	visit = func(node *lineage) {
		if node == nil || seen[node] {
			return
		}
		seen[node] = true
		if node.guard != "" {
			if modelTrue(vals, node.guard) {
				visit(node.inputs[0])
			} else {
				visit(node.inputs[1])
			}
			return
		}
		if node.source.Table != "" {
			out.Sources = append(out.Sources, node.source)
		}
		for _, input := range node.inputs {
			visit(input)
		}
		if node.op != "" && !slices.Contains(out.Operators, node.op) {
			out.Operators = append(out.Operators, node.op)
		}
	}
	visit(l)
	return out
}
