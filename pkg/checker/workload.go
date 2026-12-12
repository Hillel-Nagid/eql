package checker

import (
	"context"
	"encoding/json"
	"fmt"
	"strings"

	"eql/pkg/smt"
)

// WorkloadRequest shares one catalog, solver configuration and application
// contract across related rewrites. Q1 can be shared or supplied per item.
type WorkloadRequest struct {
	Request
	Items []WorkloadItem `json:"items"`
}

type WorkloadItem struct {
	Name     string            `json:"name"`
	Weight   int               `json:"weight,omitempty"`
	Q1       string            `json:"q1,omitempty"`
	Q2       string            `json:"q2"`
	Bindings map[string]string `json:"bindings,omitempty"`
}

type Evidence struct {
	Name       string `json:"name"`
	Weight     int    `json:"weight"`
	ReusedFrom string `json:"reused_from,omitempty"`
	Result     Result `json:"result"`
}

type WorkloadResult struct {
	Items      []Evidence        `json:"items"`
	Weight     int64             `json:"weight"`
	ByVerdict  map[Verdict]int64 `json:"by_verdict"`
	ByCoverage map[string]int64  `json:"by_coverage"`
	ByFidelity map[string]int64  `json:"by_fidelity"`
	ByBlocker  map[string]int64  `json:"by_blocker"`
}

// CheckWorkload never caches live results. Reuse is local to one call, so an
// identical SQL pair under a different contract or schema must be rechecked.
func CheckWorkload(ctx context.Context, req WorkloadRequest) (WorkloadResult, error) {
	if len(req.Items) == 0 || len(req.Items) > 1000 || req.Q2 != "" || req.ValidateDSN != "" || req.LiveValidator != nil {
		return WorkloadResult{}, fmt.Errorf("expected 1..1000 offline items with per-item q2")
	}
	out := WorkloadResult{ByVerdict: map[Verdict]int64{}, ByCoverage: map[string]int64{}, ByFidelity: map[string]int64{}, ByBlocker: map[string]int64{}}
	engine := smt.NewIncrementalEngine(req.Z3Binary)
	defer engine.Close()
	cache := make(map[string]int)
	names := make(map[string]bool)
	for i, item := range req.Items {
		if err := ctx.Err(); err != nil {
			return WorkloadResult{}, err
		}
		if item.Q1 == "" {
			item.Q1 = req.Q1
		}
		if item.Bindings == nil {
			item.Bindings = req.Bindings
		}
		if strings.TrimSpace(item.Name) == "" || names[item.Name] || item.Weight < 0 || item.Weight > 1_000_000_000 || item.Q1 == "" || item.Q2 == "" {
			return WorkloadResult{}, fmt.Errorf("invalid workload item %d: require unique name, two queries and a nonnegative weight up to 1e9", i)
		}
		names[item.Name] = true
		entry := Evidence{Name: item.Name, Weight: max(1, item.Weight)}
		item.Name, item.Weight = "", 0
		key, err := json.Marshal(item)
		if err != nil {
			return WorkloadResult{}, err
		}
		if idx, ok := cache[string(key)]; ok {
			previous := out.Items[idx]
			entry.Result, entry.ReusedFrom = previous.Result, previous.Name
		} else {
			check := req.Request
			check.Q1, check.Q2, check.Bindings = item.Q1, item.Q2, item.Bindings
			check.engine = engine
			entry.Result = Check(ctx, check)
			if entry.Result.Verdict != VerdictUnknown {
				cache[string(key)] = i
			}
		}
		r, w := entry.Result, int64(entry.Weight)
		out.Items = append(out.Items, entry)
		out.Weight += w
		out.ByVerdict[r.Verdict] += w
		out.ByCoverage[r.Coverage] += w
		out.ByFidelity[r.ModelingFidelity] += w
		reasons := map[string]bool{}
		for _, issue := range r.BlockingIssues {
			reasons[string(issue.Code)] = true
		}
		for _, reason := range r.BlockingAssumptions {
			reasons[reason] = true
		}
		for reason := range reasons {
			out.ByBlocker[reason] += w
		}
	}
	return out, nil
}
