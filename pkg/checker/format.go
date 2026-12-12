package checker

import (
	"encoding/json"
	"fmt"
	"strings"
)

// FormatJSON renders Result as indented JSON.
func (r Result) FormatJSON(pretty bool) string {
	var b []byte
	if pretty {
		b, _ = json.MarshalIndent(r, "", "  ")
	} else {
		b, _ = json.Marshal(r)
	}
	return string(b)
}

// FormatCompact renders a token-efficient structured text report designed for LLM context windows.
func (r Result) FormatCompact() string {
	var b strings.Builder
	effBound := r.EffectiveBound
	if effBound == 0 {
		effBound = r.RequestedBound
	}
	boundStr := fmt.Sprintf("%d/%d", r.VerifiedBound, effBound)
	if r.AutoBumpedBound {
		boundStr += fmt.Sprintf(" (auto-bumped from %d)", r.RequestedBound)
	}
	fmt.Fprintf(&b, "VERDICT: %s | ACTION: %s | DIALECT: %s | SEMANTICS: %s | BOUND: %s | TIME: %dms\n",
		r.Verdict, r.NextAction, r.Dialect, r.Semantics, boundStr, r.TotalElapsedMS)
	fmt.Fprintf(&b, "SUMMARY: %s\n", r.Summary)
	fmt.Fprintf(&b, "EVIDENCE: %s | SCOPE: %s | COVERAGE: %s | FIDELITY: %s | CONTRACT: %s | WITNESS: %s\n",
		r.Equivalence, r.Scope, r.Coverage, r.ModelingFidelity, r.ApplicationStatus, r.CounterexampleState)
	if len(r.BlockingAssumptions) > 0 {
		fmt.Fprintf(&b, "REQUIRES: %s\n", strings.Join(r.BlockingAssumptions, ", "))
	}
	if r.Inspection != nil {
		fmt.Fprintf(&b, "PROFILE: q1=%v q2=%v constraints=%d estimated_cost=%d\n", r.Inspection.Q1.TablesReferenced, r.Inspection.Q2.TablesReferenced, len(r.Inspection.Constraints), r.Inspection.EstimatedCost)
	}

	if len(r.BlockingIssues) > 0 {
		b.WriteString("BLOCKING ISSUES:\n")
		for _, iss := range r.BlockingIssues {
			fmt.Fprintf(&b, "  - [%s] (%s/%s) %s", iss.Code, iss.Query, iss.Category, iss.Message)
			if iss.Hint != "" {
				fmt.Fprintf(&b, " | HINT: %s", iss.Hint)
			}
			b.WriteByte('\n')
		}
	}

	if r.Counterexample != nil {
		ce := r.Counterexample
		meta := fmt.Sprintf("bound=%d, %s", ce.Bound, ce.Semantics)
		if ce.LiveVerified {
			meta += ", live-verified"
		}
		if ce.Minimized {
			meta += ", minimized"
		}
		fmt.Fprintf(&b, "COUNTEREXAMPLE (%s):\n", meta)
		fmt.Fprintf(&b, "  DIFF: %s\n", ce.DiffSummary)
		if ce.Q1Overflow || ce.Q2Overflow {
			fmt.Fprintf(&b, "  OVERFLOW: q1=%v, q2=%v\n", ce.Q1Overflow, ce.Q2Overflow)
		}
		if len(ce.Params) > 0 {
			keys := make([]string, 0, len(ce.Params))
			for k := range ce.Params {
				keys = append(keys, k)
			}
			// Deterministic sorted output
			for i := 0; i < len(keys); i++ {
				for j := i + 1; j < len(keys); j++ {
					if keys[j] < keys[i] {
						keys[i], keys[j] = keys[j], keys[i]
					}
				}
			}
			pParts := make([]string, len(keys))
			for i, k := range keys {
				v := ce.Params[k]
				if v == nil {
					pParts[i] = fmt.Sprintf("%s=NULL", k)
				} else if s, ok := v.(string); ok {
					pParts[i] = fmt.Sprintf("%s=%q", k, s)
				} else {
					pParts[i] = fmt.Sprintf("%s=%v", k, v)
				}
			}
			fmt.Fprintf(&b, "  PARAMS: %s\n", strings.Join(pParts, ", "))
		}
		for _, tbl := range ce.Tables {
			fmt.Fprintf(&b, "  TABLE %s(%s): ", tbl.Table, strings.Join(tbl.Columns, ", "))
			if len(tbl.Rows) == 0 {
				b.WriteString("<empty>\n")
			} else {
				rowStrs := make([]string, len(tbl.Rows))
				for i, row := range tbl.Rows {
					rowStrs[i] = formatCompactRow(row)
				}
				b.WriteString(strings.Join(rowStrs, ", "))
				b.WriteByte('\n')
			}
		}
		fmt.Fprintf(&b, "  Q1_OUT(%s): %s\n", strings.Join(ce.Q1Result.Columns, ", "), formatCompactRows(ce.Q1Result.Rows))
		fmt.Fprintf(&b, "  Q2_OUT(%s): %s\n", strings.Join(ce.Q2Result.Columns, ", "), formatCompactRows(ce.Q2Result.Rows))
	}

	if len(r.Caveats) > 0 {
		b.WriteString("CAVEATS:\n")
		for _, cav := range r.Caveats {
			fmt.Fprintf(&b, "  - [%s] %s", cav.Code, cav.Message)
			if cav.Hint != "" {
				fmt.Fprintf(&b, " | HINT: %s", cav.Hint)
			}
			b.WriteByte('\n')
		}
	}
	return b.String()
}

func formatCompactRows(rows [][]any) string {
	if len(rows) == 0 {
		return "<empty>"
	}
	parts := make([]string, len(rows))
	for i, r := range rows {
		parts[i] = formatCompactRow(r)
	}
	return strings.Join(parts, ", ")
}

func formatCompactRow(row []any) string {
	parts := make([]string, len(row))
	for i, v := range row {
		if v == nil {
			parts[i] = "NULL"
		} else if s, ok := v.(string); ok {
			parts[i] = fmt.Sprintf("%q", s)
		} else {
			parts[i] = fmt.Sprintf("%v", v)
		}
	}
	return "(" + strings.Join(parts, ", ") + ")"
}
