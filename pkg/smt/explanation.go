package smt

import (
	"fmt"
	"reflect"
	"slices"
	"strings"
)

// Explanation separates the observable difference from repair advice. Q1 and
// Q2 are indexed exactly like the result rows, including repeated occurrences.
type Explanation struct {
	Classification string           `json:"classification"`
	Reason         string           `json:"reason"`
	Repair         string           `json:"repair"`
	Locations      []ClauseLocation `json:"locations,omitempty"`
	Q1             []RowTrace       `json:"q1_provenance,omitempty"`
	Q2             []RowTrace       `json:"q2_provenance,omitempty"`
	Rejected       []RejectedRow    `json:"rejected,omitempty"`
	Witness        []WitnessRow     `json:"witness,omitempty"`
	Limitations    []string         `json:"limitations,omitempty"`
	modelRows      [2][][]any
}

type ClauseLocation struct {
	Query  string `json:"query"`
	Clause string `json:"clause"`
	Line   int    `json:"line"`   // one-based
	Column int    `json:"column"` // one-based
}

type RejectedRow struct {
	RowTrace
	Query    string `json:"query"`
	Operator string `json:"operator"`
	Unknown  bool   `json:"unknown,omitempty"` // SQL UNKNOWN, not FALSE
}

type WitnessRow struct {
	Query        string `json:"query"`
	Row          int    `json:"row"` // zero-based output row
	Multiplicity int    `json:"multiplicity"`
}

func (e *encoder) explain(ce *Counterexample, vals map[string]ModelVal, r1, r2 *SymRel) *Explanation {
	output := func(rel *SymRel, bound []boundRow) []RowTrace {
		var rows []RowTrace
		for i, b := range bound {
			if !vals[b.delVar].BoolVal {
				rows = append(rows, rel.Rows[i].why.decode(vals))
			}
		}
		return rows
	}
	x := &Explanation{
		Q1: output(r1, e.q1OutSym), Q2: output(r2, e.q2OutSym),
		modelRows: [2][][]any{ce.Q1Result.Rows, ce.Q2Result.Rows},
	}
	if ce.Q1Error != "" {
		x.Q1 = nil
	}
	if ce.Q2Error != "" {
		x.Q2 = nil
	}
	for _, r := range e.trace.rejected {
		if !modelTrue(vals, r.inputDel) && modelTrue(vals, r.outputDel) {
			x.Rejected = append(x.Rejected, RejectedRow{
				RowTrace: r.why.decode(vals), Query: fmt.Sprintf("q%d", r.query),
				Operator: r.why.op, Unknown: modelTrue(vals, r.unknown),
			})
		}
	}
	x.classify(ce)
	return x
}

// RefreshExplanation prevents live validation and deletion-based minimization
// from attributing the new results to stale symbolic rows.
func (ce *Counterexample) RefreshExplanation() {
	x := ce.Explanation
	if x != nil && !ce.Minimized && (!ce.LiveVerified ||
		reflect.DeepEqual(x.modelRows, [2][][]any{ce.Q1Result.Rows, ce.Q2Result.Rows})) {
		return
	}
	ce.Explanation = &Explanation{Limitations: []string{"Symbolic row lineage unavailable for these results."}}
	ce.Explanation.classify(ce)
}

func (x *Explanation) classify(ce *Counterexample) {
	x.Reason = ce.DiffSummary
	if ce.Q1Overflow != ce.Q2Overflow {
		x.Classification = "overflow"
		x.Repair = "Preserve integer widths and cast before arithmetic that may overflow."
		return
	}
	if ce.Q1Error != ce.Q2Error || strings.Contains(ce.DiffSummary, "asymmetric runtime error") {
		x.Classification = "runtime_error"
		x.Repair = "Preserve the failing expression's input domain and error behavior."
		return
	}
	left, right := ce.Q1Result.Rows, ce.Q2Result.Rows
	count := func(rows [][]any) map[string]int {
		m := make(map[string]int)
		for _, row := range rows {
			m[formatRow(row)]++
		}
		return m
	}
	a, b := count(left), count(right)
	add := func(q string, i, n int) {
		x.Witness = append(x.Witness, WitnessRow{Query: q, Row: i, Multiplicity: n})
	}
	if ce.Semantics == "list" && reflect.DeepEqual(a, b) {
		for i, row := range left {
			k, other := formatRow(row), formatRow(right[i])
			if k != other {
				add("q1", i, a[k])
				add("q2", i, b[other])
				x.Classification = "order"
				x.Repair = "Match ORDER BY direction, NULL placement, and deterministic tie breakers."
				return
			}
		}
	}

	// Compare multiplicities even when total sizes differ. Select a concrete
	// occurrence rather than guessing which positional rows correspond in a bag.
	for side, rows := range [2][][]any{left, right} {
		for i, row := range rows {
			k := formatRow(row)
			if a[k] == b[k] {
				continue
			}
			if a[k] > 0 && b[k] > 0 {
				for j, r := range left {
					if formatRow(r) == k {
						add("q1", j, a[k])
					}
				}
				for j, r := range right {
					if formatRow(r) == k {
						add("q2", j, b[k])
					}
				}
				x.Classification = "multiplicity"
				x.Reason = fmt.Sprintf("Row %s occurs %d time(s) in q1 and %d time(s) in q2.", k, a[k], b[k])
				x.Repair = "Preserve duplicate counts: compare join fan-out, DISTINCT, and ALL on set operations."
				return
			}
			add(fmt.Sprintf("q%d", side+1), i, a[k]+b[k])
			break
		}
	}
	x.Classification = "value"
	x.Repair = "Compare projected expressions, casts, and NULL handling for the differing rows."
	if len(x.Witness) == 1 {
		x.Classification = "missing_row"
		if x.Witness[0].Query == "q2" {
			x.Classification = "extra_row"
		}
		x.Repair = "Preserve row eligibility: check filters, join predicates, and unmatched rows."
	}
	for _, w := range x.Witness {
		out := x.Q1
		if w.Query == "q2" {
			out = x.Q2
		}
		if w.Row >= len(out) {
			continue
		}
		source := out[w.Row]
		for _, drop := range x.Rejected {
			if w.Query == drop.Query || !slices.ContainsFunc(source.Sources, func(r RowRef) bool {
				return slices.Contains(drop.Sources, r)
			}) {
				continue
			}
			if drop.Unknown {
				x.Classification = "null_semantics"
				x.Reason += fmt.Sprintf("; %s %s rejected a contributing input because the predicate was UNKNOWN", drop.Query, drop.Operator)
				x.Repair = "Preserve SQL three-valued logic; check nullable comparisons and NOT IN against nullable inputs."
				return
			}
			if drop.Operator == "LIMIT/OFFSET" {
				x.Classification = "limit"
				x.Repair = "Match LIMIT, OFFSET, and the ordering used before slicing."
				return
			}
		}
		for _, op := range source.Operators {
			switch op {
			case "GROUP BY", "AGGREGATE", "HAVING":
				x.Classification = "aggregation"
				x.Repair = "Preserve grouping keys, empty-input behavior, HAVING, and how aggregates treat NULLs."
			case "JOIN (unmatched left)", "JOIN (unmatched right)":
				x.Classification = "outer_join"
				x.Repair = "Preserve unmatched rows; check outer-join direction and ON versus WHERE placement."
			}
		}
	}
}
