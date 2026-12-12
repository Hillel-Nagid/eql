package checker

import (
	"context"
	"fmt"
	"strings"
	"time"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
	"eql/pkg/schema"
)

// FragmentRequest verifies equivalence of an isolated SQL fragment — either a named CTE
// extracted from two full WITH queries, or two standalone subqueries checked against
// the base schema augmented with optional virtual context tables (representing upstream CTEs).
type FragmentRequest struct {
	Dialect             dialect.Dialect      `json:"dialect"`
	Schema              *schema.Schema       `json:"schema,omitempty"`
	DDL                 string               `json:"ddl,omitempty"`
	ContextDDL          string               `json:"context_ddl,omitempty"`    // optional CREATE TABLE DDL for abstract upstream CTEs/subqueries
	ContextTables       []schema.Table       `json:"context_tables,omitempty"` // optional structured virtual tables
	Q1                  string               `json:"q1"`
	Q2                  string               `json:"q2"`
	TargetCTE           string               `json:"target_cte,omitempty"` // if set, extracts and verifies this CTE from Q1 and Q2
	ApplicationContract *ApplicationContract `json:"application_contract,omitempty"`
	MaxBound            int                  `json:"max_bound,omitempty"`
	AutoBound           bool                 `json:"auto_bound,omitempty"`
	TimeoutPerN         time.Duration        `json:"timeout_per_n,omitempty"`
	StrictNumeric       bool                 `json:"strict_numeric,omitempty"`
	StrictOrderBy       bool                 `json:"strict_order_by,omitempty"`
	Minimize            bool                 `json:"minimize_counterexample,omitempty"`
	ValidateDSN         string               `json:"validate_dsn,omitempty"`
	Z3Binary            string               `json:"z3_binary,omitempty"`
}

// CheckFragment verifies equivalence of a targeted CTE or subquery fragment.
func CheckFragment(ctx context.Context, req FragmentRequest) (res Result) {
	defer func() {
		res.assess("fragment")
		res.Summary = "Fragment only (downstream SQL not checked): " + res.Summary
	}()
	start := time.Now()
	d, err := dialect.Parse(string(req.Dialect))
	if err != nil {
		return Result{
			Verdict:        VerdictInvalidQuery,
			NextAction:     ActionFixQueryOrSchema,
			Summary:        err.Error(),
			TotalElapsedMS: time.Since(start).Milliseconds(),
		}
	}

	// 1. Resolve base schema + merge optional virtual ContextDDL / ContextTables.
	var baseSchema *schema.Schema
	if req.Schema != nil || strings.TrimSpace(req.DDL) != "" {
		var issues []frontend.Issue
		baseSchema, issues = resolveSchema(d, req.Schema, req.DDL)
		if len(issues) > 0 {
			return Result{
				Verdict:        VerdictInvalidQuery,
				NextAction:     ActionFixQueryOrSchema,
				Dialect:        d,
				Summary:        issues[0].Message,
				BlockingIssues: issues,
				TotalElapsedMS: time.Since(start).Milliseconds(),
			}
		}
	} else {
		baseSchema = &schema.Schema{}
	}

	merged := &schema.Schema{
		Tables:      append([]schema.Table(nil), baseSchema.Tables...),
		Constraints: append([]schema.Constraint(nil), baseSchema.Constraints...),
	}
	mergedDDL := strings.TrimSpace(req.DDL)
	if strings.TrimSpace(req.ContextDDL) != "" {
		ctxSchema, _, err := schema.ParseDDL(d, req.ContextDDL)
		if err != nil {
			return Result{
				Verdict:    VerdictInvalidQuery,
				NextAction: ActionFixQueryOrSchema,
				Dialect:    d,
				Summary:    fmt.Sprintf("failed to parse context_ddl: %v", err),
				BlockingIssues: []frontend.Issue{{
					Code:     frontend.CodeSyntaxError,
					Severity: frontend.SeverityBlocking,
					Category: frontend.CategorySchema,
					Query:    "context_ddl",
					Message:  err.Error(),
				}},
				TotalElapsedMS: time.Since(start).Milliseconds(),
			}
		}
		merged.Tables = append(merged.Tables, ctxSchema.Tables...)
		merged.Constraints = append(merged.Constraints, ctxSchema.Constraints...)
		if mergedDDL != "" {
			mergedDDL += "\n" + strings.TrimSpace(req.ContextDDL)
		} else {
			mergedDDL = strings.TrimSpace(req.ContextDDL)
		}
	}
	if len(req.ContextTables) > 0 {
		merged.Tables = append(merged.Tables, req.ContextTables...)
	}

	// 2. If TargetCTE is specified, extract the target CTE (plus any preceding CTEs it may reference)
	// from both Q1 and Q2 so only that slice of the pipeline is verified.
	q1 := req.Q1
	q2 := req.Q2
	if cteName := strings.TrimSpace(req.TargetCTE); cteName != "" {
		ext1, ok1 := extractCTEQuery(q1, cteName)
		if !ok1 {
			return Result{
				Verdict:    VerdictInvalidQuery,
				NextAction: ActionFixQueryOrSchema,
				Dialect:    d,
				Summary:    fmt.Sprintf("target CTE %q not found in q1", cteName),
				BlockingIssues: []frontend.Issue{{
					Code:     frontend.CodeUnknownTable,
					Severity: frontend.SeverityBlocking,
					Category: frontend.CategorySchema,
					Query:    "q1",
					Message:  fmt.Sprintf("CTE %q was not found in the WITH clause of q1", cteName),
				}},
				TotalElapsedMS: time.Since(start).Milliseconds(),
			}
		}
		ext2, ok2 := extractCTEQuery(q2, cteName)
		if !ok2 {
			return Result{
				Verdict:    VerdictInvalidQuery,
				NextAction: ActionFixQueryOrSchema,
				Dialect:    d,
				Summary:    fmt.Sprintf("target CTE %q not found in q2", cteName),
				BlockingIssues: []frontend.Issue{{
					Code:     frontend.CodeUnknownTable,
					Severity: frontend.SeverityBlocking,
					Category: frontend.CategorySchema,
					Query:    "q2",
					Message:  fmt.Sprintf("CTE %q was not found in the WITH clause of q2", cteName),
				}},
				TotalElapsedMS: time.Since(start).Milliseconds(),
			}
		}
		q1, q2 = ext1, ext2
	}

	res = Check(ctx, Request{
		Dialect:                d,
		Schema:                 merged,
		DDL:                    mergedDDL,
		Q1:                     q1,
		Q2:                     q2,
		MaxBound:               req.MaxBound,
		AutoBound:              req.AutoBound,
		TimeoutPerN:            req.TimeoutPerN,
		StrictNumeric:          req.StrictNumeric,
		StrictOrderBy:          req.StrictOrderBy,
		ApplicationContract:    req.ApplicationContract,
		MinimizeCounterexample: req.Minimize,
		ValidateDSN:            req.ValidateDSN,
		Z3Binary:               req.Z3Binary,
	})
	res.TotalElapsedMS = time.Since(start).Milliseconds()
	return res
}

// extractCTEQuery extracts a named CTE from a top-level `WITH c1 AS (...), target AS (...) SELECT ...`
// query, preserving any preceding CTE definitions that `target` may depend on.
func extractCTEQuery(sql, targetCTE string) (string, bool) {
	s := strings.TrimSpace(sql)
	// Scan CTE definitions inside top-level WITH clause.
	type cteSpan struct {
		name       string
		reference  string
		raw        string // full `name [(cols)] AS (...)`
		body       string // inner query inside parens
		hasColumns bool
	}
	i := 0
	n := len(s)
	skipWS := func() {
		for i < n {
			if s[i] == ' ' || s[i] == '\t' || s[i] == '\n' || s[i] == '\r' {
				i++
				continue
			}
			if s[i] == '-' && i+1 < n && s[i+1] == '-' {
				for i < n && s[i] != '\n' {
					i++
				}
				continue
			}
			if s[i] == '/' && i+1 < n && s[i+1] == '*' {
				i += 2
				for i+1 < n && !(s[i] == '*' && s[i+1] == '/') {
					i++
				}
				if i+1 < n {
					i += 2
				}
				continue
			}
			break
		}
	}

	skipWS()
	// sqlc -- name: annotations and application tracing comments can precede WITH.
	if i+4 >= n || !strings.EqualFold(s[i:i+4], "WITH") || isSQLIdentOrDigit(s[i+4]) {
		return "", false
	}
	i += 4
	skipWS()
	// Optional RECURSIVE keyword
	if i+9 <= n && strings.EqualFold(s[i:i+9], "RECURSIVE") && (i+9 == n || !isSQLIdentOrDigit(s[i+9])) {
		i += 9
		skipWS()
	}

	var ctes []cteSpan
	for i < n {
		skipWS()
		cteStart := i
		// Read CTE name (optionally quoted).
		var name string
		if i < n && (s[i] == '"' || s[i] == '`') {
			q := s[i]
			i++
			ns := i
			for i < n && s[i] != q {
				i++
			}
			name = s[ns:i]
			if i < n {
				i++
			}
		} else {
			ns := i
			for i < n && isSQLIdentOrDigit(s[i]) {
				i++
			}
			name = s[ns:i]
		}
		if name == "" {
			break
		}
		reference := s[cteStart:i]
		skipWS()
		// Optional column list (c1, c2)
		hasColumns := i < n && s[i] == '('
		if hasColumns {
			end := findMatchingParen(s, i)
			if end < 0 {
				return "", false
			}
			i = end + 1
			skipWS()
		}
		// Expect AS
		if i+2 > n || !strings.EqualFold(s[i:i+2], "AS") || (i+2 < n && isSQLIdentOrDigit(s[i+2])) {
			break
		}
		i += 2
		skipWS()
		// Optional MATERIALIZED / NOT MATERIALIZED (Postgres)
		if i+3 <= n && strings.EqualFold(s[i:i+3], "NOT") && (i+3 == n || !isSQLIdentOrDigit(s[i+3])) {
			i += 3
			skipWS()
		}
		if i+12 <= n && strings.EqualFold(s[i:i+12], "MATERIALIZED") && (i+12 == n || !isSQLIdentOrDigit(s[i+12])) {
			i += 12
			skipWS()
		}
		if i >= n || s[i] != '(' {
			return "", false
		}
		bodyStart := i + 1
		bodyEnd := findMatchingParen(s, i)
		if bodyEnd < 0 {
			return "", false
		}
		body := strings.TrimSpace(s[bodyStart:bodyEnd])
		raw := strings.TrimSpace(s[cteStart : bodyEnd+1])
		ctes = append(ctes, cteSpan{name: name, reference: reference, raw: raw, body: body, hasColumns: hasColumns})
		i = bodyEnd + 1
		skipWS()
		if i < n && s[i] == ',' {
			i++
			continue
		}
		break
	}

	targetIdx := -1
	for idx, c := range ctes {
		if strings.EqualFold(c.name, targetCTE) {
			targetIdx = idx
			break
		}
	}
	if targetIdx < 0 {
		return "", false
	}
	if ctes[targetIdx].hasColumns {
		// Keep the target declaration so projection aliases and arity are checked.
		var defs []string
		for _, c := range ctes[:targetIdx+1] {
			defs = append(defs, c.raw)
		}
		return "WITH " + strings.Join(defs, ", ") + " SELECT * FROM " + ctes[targetIdx].reference, true
	}
	if targetIdx == 0 {
		return ctes[0].body, true
	}
	var prefix []string
	for k := 0; k < targetIdx; k++ {
		prefix = append(prefix, ctes[k].raw)
	}
	return fmt.Sprintf("WITH %s %s", strings.Join(prefix, ", "), ctes[targetIdx].body), true
}

func findMatchingParen(s string, openIdx int) int {
	depth := 0
	n := len(s)
	for i := openIdx; i < n; i++ {
		c := s[i]
		if c == '-' && i+1 < n && s[i+1] == '-' {
			for i < n && s[i] != '\n' {
				i++
			}
			continue
		}
		if c == '/' && i+1 < n && s[i+1] == '*' {
			i += 2
			for i+1 < n && !(s[i] == '*' && s[i+1] == '/') {
				i++
			}
			if i+1 < n {
				i++
			}
			continue
		}
		if c == '\'' || c == '"' || c == '`' {
			q := c
			i++
			for i < n {
				if s[i] == q {
					if i+1 < n && s[i+1] == q {
						i += 2
						continue
					}
					break
				}
				i++
			}
			continue
		}
		if c == '(' {
			depth++
		} else if c == ')' {
			depth--
			if depth == 0 {
				return i
			}
		}
	}
	return -1
}
