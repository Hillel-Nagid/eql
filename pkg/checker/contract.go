package checker

import (
	"context"
	"fmt"
	"slices"
	"strings"

	"eql/pkg/frontend"
	"eql/pkg/schema"
)

// ApplicationContract opts into driver-visible signature checks. The first
// query is the baseline. Cardinality is many (default), one or zero_or_one.
type ApplicationContract struct {
	RequireOrder bool   `json:"require_order,omitempty"`
	Cardinality  string `json:"cardinality,omitempty"`
}

type Signature struct {
	Columns    []OutputColumn             `json:"columns"`
	Parameters []frontend.DriverParameter `json:"parameters,omitempty"`
	Ordered    bool                       `json:"ordered"`
}

type OutputColumn struct {
	Name      string          `json:"name"`
	Type      schema.DataType `json:"type"`
	RawType   string          `json:"raw_type,omitempty"`
	Nullable  bool            `json:"nullable"`
	BitWidth  int             `json:"bit_width,omitempty"`
	Unsigned  bool            `json:"unsigned,omitempty"`
	Precision int             `json:"precision,omitempty"`
	Scale     int             `json:"scale,omitempty"`
	Collation string          `json:"collation,omitempty"`
}

func signature(q *frontend.SingleAnalysis) *Signature {
	if q == nil || q.IR == nil {
		return nil
	}
	s := &Signature{Parameters: q.Parameters, Ordered: q.Profile.HasOrderBy}
	for _, a := range q.IR.OutputAttrs() {
		name := a.Label
		if name == "" {
			name = a.Name
		}
		s.Columns = append(s.Columns, OutputColumn{name, a.Type, a.RawType, a.Nullable, a.BitWidth, a.Unsigned, a.Precision, a.Scale, a.Collation})
	}
	return s
}

func (c ApplicationContract) differences(a, b *Signature) []string {
	var diffs []string
	if a.Ordered != b.Ordered || c.RequireOrder && !b.Ordered {
		diffs = append(diffs, "required top-level ordering is missing or changed")
	}
	if !slices.Equal(a.Parameters, b.Parameters) {
		diffs = append(diffs, "parameter names, positions, nullability, or types changed")
	}
	if len(a.Columns) != len(b.Columns) {
		diffs = append(diffs, "output column count changed")
	}
	for i := range min(len(a.Columns), len(b.Columns)) {
		x, y := a.Columns[i], b.Columns[i]
		if x != y {
			diffs = append(diffs, fmt.Sprintf("output %d changed: %+v -> %+v", i+1, x, y))
		}
	}
	return diffs
}

func checkCardinality(ctx context.Context, req Request, res *Result) {
	// Equivalence implies the same row count. Check the original once against
	// an empty relation, looking for a violating count within the same bounds.
	if req.ApplicationContract == nil || res.ApplicationStatus != "preserved" {
		return
	}
	predicate := ""
	switch req.ApplicationContract.Cardinality {
	case "", "many":
		return
	case "one":
		predicate = "<> 1"
	case "zero_or_one":
		predicate = "> 1"
	default:
		res.ApplicationStatus = "changed"
		res.ContractDifferences = []string{"cardinality must be many, one or zero_or_one"}
		res.Verdict, res.Summary = VerdictInvalidQuery, res.ContractDifferences[0]
		return
	}
	if req.StaticOnly || (res.Verdict != VerdictEquivalent && res.Verdict != VerdictEquivalentBounded) {
		res.ApplicationStatus = "inconclusive"
		return
	}
	req.ApplicationContract = nil
	req.Q1 = "SELECT COUNT(*) FROM (\n" + strings.TrimSuffix(strings.TrimSpace(req.Q1), ";") + "\n) AS _eql_output HAVING COUNT(*) " + predicate
	req.Q2 = "SELECT 0 WHERE 1=0"
	req.Bindings = nil // the synthetic candidate has no placeholders
	req.ValidateDSN, req.LiveValidator = "", nil
	req.MaxBound, req.AutoBound = res.EffectiveBound, false
	check := Check(ctx, req)
	switch check.Verdict {
	case VerdictEquivalent, VerdictEquivalentBounded:
		res.ApplicationStatus = "preserved_bounded"
	case VerdictNotEquivalent:
		res.ApplicationStatus = "changed"
		res.ContractDifferences = []string{"original and candidate violate the requested result cardinality"}
		res.Counterexample = check.Counterexample
		res.Verdict = VerdictInvalidQuery
		res.Summary = res.ContractDifferences[0]
	default:
		res.ApplicationStatus = "inconclusive"
		res.ContractDifferences = []string{"cannot establish result cardinality: " + check.Summary}
		res.require("CARDINALITY_UNVERIFIED")
	}
}
