// Package plan compares two SELECT plans on a live database. A favorable
// comparison is performance evidence only; it does not establish equivalence.
package plan

import (
	"context"
	"fmt"
	"math"
	"strings"
	"time"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
	"eql/pkg/schema"
)

type Request struct {
	Dialect    dialect.Dialect `json:"dialect"`
	DSN        string          `json:"dsn"`
	Q1         string          `json:"q1"`
	Q2         string          `json:"q2"`
	Profiles   []Profile       `json:"profiles,omitempty"`
	Analyze    bool            `json:"analyze,omitempty"` // executes both SELECTs
	TimeoutMS  int             `json:"timeout_ms,omitempty"`
	Thresholds Thresholds      `json:"thresholds,omitempty"`
}

// Thresholds are inclusive ceilings on Q2 / Q1, applied independently to
// each profile. Zero selects the defaults; timing is only checked with ANALYZE.
type Thresholds struct {
	MaxCostRatio float64 `json:"max_cost_ratio,omitempty"`
	MaxTimeRatio float64 `json:"max_time_ratio,omitempty"`
}

type Result struct {
	Dialect       dialect.Dialect `json:"dialect"`
	ServerVersion string          `json:"server_version"`
	Snapshot      string          `json:"snapshot"`
	Analyze       bool            `json:"analyze"`
	Thresholds    Thresholds      `json:"thresholds"`
	Profiles      []Comparison    `json:"profiles"`
	Regressed     bool            `json:"regressed"`
	NextAction    string          `json:"next_action"`
}

type Comparison struct {
	Name      string     `json:"name"`
	Q1        Metrics    `json:"q1"`
	Q2        Metrics    `json:"q2"`
	CostRatio *float64   `json:"cost_ratio,omitempty"`
	TimeRatio *float64   `json:"time_ratio,omitempty"`
	Regressed bool       `json:"regressed"`
	Feedback  []Feedback `json:"feedback,omitempty"`
}

type Feedback struct {
	Code string `json:"code"`
	Hint string `json:"hint"`
}

func (c *Comparison) compare(a, b *float64, threshold float64, metric string) *float64 {
	if a == nil || b == nil {
		c.Feedback = append(c.Feedback, Feedback{metric + "_UNAVAILABLE", "The server did not report both measurements; do not infer a speedup."})
		return nil
	}
	if *b > *a*threshold {
		c.Regressed = true
		c.Feedback = append(c.Feedback, Feedback{metric + "_REGRESSION", "Revise the rewrite for this parameter profile and recheck both plans."})
	}
	if *a == 0 {
		return nil // ratio undefined, including 0/0
	}
	r := *b / *a
	if math.IsInf(r, 0) {
		return nil
	}
	return &r
}

func compare(name string, a, b Metrics, t Thresholds, analyze bool) Comparison {
	c := Comparison{Name: name, Q1: a, Q2: b}
	c.CostRatio = c.compare(a.Cost, b.Cost, t.MaxCostRatio, "COST")
	if analyze {
		c.TimeRatio = c.compare(a.ExecutionMS, b.ExecutionMS, t.MaxTimeRatio, "TIME")
	}
	if len(b.FullScans) > len(a.FullScans) {
		c.Feedback = append(c.Feedback, Feedback{"MORE_FULL_SCANS", "Check whether new predicates or casts prevent indexed lookups."})
	}
	if b.Sorts > a.Sorts {
		c.Feedback = append(c.Feedback, Feedback{"MORE_SORTS", "Check if an index can supply the required ordering."})
	}
	if b.TempTables > a.TempTables {
		c.Feedback = append(c.Feedback, Feedback{"MORE_TEMP_TABLES", "Check whether the rewrite introduced unnecessary materialization."})
	}
	return c
}

type boundProfile struct {
	name string
	args [2][]any
}

func (r *Request) validate() ([2]query, []boundProfile, error) {
	var qs [2]query
	if !r.Dialect.Valid() || strings.TrimSpace(r.DSN) == "" {
		return qs, nil, fmt.Errorf("dialect (postgres or mysql) and dsn are required")
	}
	if r.TimeoutMS == 0 {
		r.TimeoutMS = 10000
	}
	if r.TimeoutMS < 1 || r.TimeoutMS > 300000 {
		return qs, nil, fmt.Errorf("timeout_ms must be between 1 and 300000")
	}
	if r.Thresholds.MaxCostRatio == 0 {
		r.Thresholds.MaxCostRatio = 1.1
	}
	if r.Thresholds.MaxTimeRatio == 0 {
		r.Thresholds.MaxTimeRatio = 1.2
	}
	for _, v := range []float64{r.Thresholds.MaxCostRatio, r.Thresholds.MaxTimeRatio} {
		if v < 1 || math.IsNaN(v) || math.IsInf(v, 0) {
			return qs, nil, fmt.Errorf("regression ratios must be finite and at least one")
		}
	}
	for i, input := range []string{r.Q1, r.Q2} {
		q, err := prepare(r.Dialect, input)
		if err != nil {
			return qs, nil, fmt.Errorf("q%d: %w", i+1, err)
		}
		qs[i] = q
	}
	if len(r.Profiles) == 0 {
		r.Profiles = []Profile{{Name: "default"}}
	}
	profiles := make([]boundProfile, len(r.Profiles))
	seen := map[string]bool{}
	for i, p := range r.Profiles {
		if strings.TrimSpace(p.Name) == "" || seen[p.Name] {
			return qs, nil, fmt.Errorf("profile names must be nonempty and unique")
		}
		seen[p.Name] = true
		profiles[i].name = p.Name
		for j, q := range qs {
			args, err := q.args(p)
			if err != nil {
				return qs, nil, fmt.Errorf("profile %q q%d: %w", p.Name, j+1, err)
			}
			profiles[i].args[j] = args
		}
	}
	return qs, profiles, nil
}

// Run uses one read-only repeatable-read transaction across both queries and
// all profiles. Use trusted schemas on an isolated replica: read-only mode
// cannot make arbitrary user-defined code safe or prevent resource exhaustion.
func Run(ctx context.Context, r Request) (Result, error) {
	qs, profiles, err := r.validate()
	if err != nil {
		return Result{}, err
	}
	ctx, cancel := context.WithTimeout(ctx, time.Duration(r.TimeoutMS)*time.Millisecond)
	defer cancel()
	db, err := open(r)
	if err != nil {
		return Result{}, err
	}
	defer db.Close()
	schemaSQL := "SELECT current_schema()"
	if r.Dialect == dialect.MySQL {
		schemaSQL = "SELECT DATABASE()"
	}
	var namespace string
	if err := db.QueryRowContext(ctx, schemaSQL).Scan(&namespace); err != nil {
		return Result{}, dbError(ctx, "determine active schema", err)
	}
	s, _, err := schema.IntrospectSQLDB(ctx, db, r.Dialect, namespace)
	if err != nil {
		return Result{}, dbError(ctx, "introspect schema", err)
	}
	tables := make(map[string]bool)
	for i, input := range []string{r.Q1, r.Q2} {
		id := fmt.Sprintf("q%d", i+1)
		a := frontend.AnalyzeSingle(r.Dialect, id, input, s)
		for _, issue := range a.Issues {
			if issue.Severity == frontend.SeverityBlocking {
				return Result{}, fmt.Errorf("%s: %s: %s", id, issue.Code, issue.Message)
			}
		}
		if a.IR == nil {
			return Result{}, fmt.Errorf("%s: expected a supported read-only SELECT", id)
		}
		if err := checkScope(r.Dialect, qs[i].sql, namespace); err != nil {
			return Result{}, fmt.Errorf("%s: %w", id, err)
		}
		for _, table := range a.Profile.TablesReferenced {
			tables[table] = true
		}
	}
	tx, version, err := begin(ctx, db, r)
	if err != nil {
		return Result{}, err
	}
	defer tx.Rollback()
	if err := checkSnapshot(ctx, tx, r.Dialect, namespace, tables); err != nil {
		return Result{}, err
	}
	res := Result{
		Dialect: r.Dialect, ServerVersion: version, Analyze: r.Analyze,
		Snapshot: "read_only_repeatable_read", Thresholds: r.Thresholds,
		NextAction: "verify_equivalence",
	}
	for _, p := range profiles {
		var metrics [2]Metrics
		for i, q := range qs {
			metrics[i], err = explain(ctx, tx, r, q.sql, p.args[i])
			if err != nil {
				return Result{}, fmt.Errorf("profile %q q%d: %w", p.name, i+1, err)
			}
		}
		c := compare(p.name, metrics[0], metrics[1], r.Thresholds, r.Analyze)
		res.Profiles = append(res.Profiles, c)
		res.Regressed = res.Regressed || c.Regressed
		if c.Q1.Cost == nil || c.Q2.Cost == nil {
			res.NextAction = "review_missing_estimates"
		}
	}
	if res.Regressed {
		res.NextAction = "revise_rewrite"
	}
	return res, nil
}
