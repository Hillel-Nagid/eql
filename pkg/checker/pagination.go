package checker

import (
	"context"
	"fmt"
	"slices"
	"strings"
	"time"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
	"eql/pkg/ir"
	"eql/pkg/schema"
	"eql/pkg/smt"
)

// PaginationRequest compares an offset endpoint with a cursor endpoint on one
// database snapshot. QFirst defaults to page 1 of QOffset. QKeyset supplies the
// continuation query. All three are ordered templates: page_size supplies the
// LIMIT and QOffset advances by page_size. An explicit LIMIT must match.
type PaginationRequest struct {
	Dialect       dialect.Dialect `json:"dialect"`
	Schema        *schema.Schema  `json:"schema,omitempty"`
	DDL           string          `json:"ddl,omitempty"`
	QOffset       string          `json:"q_offset"`
	QFirst        string          `json:"q_first,omitempty"`
	QKeyset       string          `json:"q_keyset"`
	CursorColumns []string        `json:"cursor_columns"`
	CursorParams  []string        `json:"cursor_params,omitempty"` // defaults to $1, $2, ... (also positions of MySQL ?)
	PageSize      int             `json:"page_size"`
	MaxPages      int             `json:"max_pages,omitempty"` // defaults to two
	MaxBound      int             `json:"max_bound,omitempty"`
	AutoBound     bool            `json:"auto_bound,omitempty"`
	AutoBoundCap  int             `json:"auto_bound_cap,omitempty"`
	TimeoutPerN   time.Duration   `json:"timeout_per_n,omitempty"`
	StrictNumeric bool            `json:"strict_numeric,omitempty"`
	CheckOverflow bool            `json:"check_overflow,omitempty"`
	Z3Binary      string          `json:"z3_binary,omitempty"`
}

type PaginationPage struct {
	Page      int     `json:"page"`
	Offset    int     `json:"offset"`
	Verdict   Verdict `json:"verdict"`
	ElapsedMS int64   `json:"elapsed_ms"`
}

// PaginationResult reports the first failing page. Counterexample outputs
// contain just that page, while PreviousRows holds its already-verified prefix.
type PaginationResult struct {
	Result
	PageSize        int              `json:"page_size"`
	MaxPages        int              `json:"max_pages"`
	Pages           []PaginationPage `json:"pages,omitempty"`
	FailingPage     int              `json:"failing_page,omitempty"`
	PreviousRows    [][]any          `json:"previous_rows,omitempty"`
	Cursor          []any            `json:"cursor,omitempty"`
	NextCursor      []any            `json:"next_cursor,omitempty"`
	Gap             bool             `json:"gap,omitempty"`
	Duplicate       bool             `json:"duplicate,omitempty"`
	CursorStalled   bool             `json:"cursor_stalled,omitempty"`
	CursorRegressed bool             `json:"cursor_regressed,omitempty"`
	OrderMismatch   bool             `json:"order_mismatch,omitempty"`
}

func (r *PaginationResult) block(issue *frontend.Issue) {
	r.BlockingIssues = []frontend.Issue{*issue}
	r.Summary = issue.Message
	r.Verdict, r.NextAction = VerdictInvalidQuery, ActionFixQueryOrSchema
	if issue.Category == frontend.CategoryUnsupported {
		r.Verdict, r.NextAction = VerdictUnsupported, ActionFallbackDBTest
	}
}

// CheckPagination verifies each page in order, including the empty page after
// an exact multiple of page_size. A short page ends the traversal.
func CheckPagination(ctx context.Context, req PaginationRequest) (res PaginationResult) {
	start := time.Now()
	defer func() {
		if res.Verdict == VerdictEquivalentBounded {
			res.require("FIXED_SNAPSHOT")
		}
		res.assess("pagination")
		res.TotalElapsedMS = time.Since(start).Milliseconds()
	}()
	if req.Dialect == "" {
		req.Dialect = dialect.Postgres
	}
	if req.MaxBound == 0 {
		req.MaxBound = DefaultMaxBound
	}
	if req.MaxPages == 0 {
		req.MaxPages = 2
	}
	if req.TimeoutPerN <= 0 {
		req.TimeoutPerN = DefaultTimeoutPerN
	}
	d, err := dialect.Parse(string(req.Dialect))
	res.Result = Result{Dialect: d, Method: "static", Semantics: "list", RequestedBound: req.MaxBound, EffectiveBound: req.MaxBound}
	res.PageSize, res.MaxPages = req.PageSize, req.MaxPages
	if err != nil {
		res.block(pageIssue("pagination", frontend.CodeSyntaxError, frontend.CategorySyntax, err.Error()))
		return
	}
	if req.PageSize <= 0 || req.MaxBound < 1 || req.MaxPages < 2 || req.PageSize > int(^uint(0)>>1)/req.MaxPages {
		res.block(pageIssue("pagination", "INVALID_PAGE_RANGE", frontend.CategorySemantics,
			"page_size and max_bound must be positive; max_pages must be at least two and the page range must fit in an integer"))
		return
	}
	res.RecommendedMinBound = (req.MaxPages-1)*req.PageSize + 1
	if req.AutoBound {
		if req.AutoBoundCap <= 0 {
			req.AutoBoundCap = DefaultAutoBoundCap
		}
		res.EffectiveBound = max(req.MaxBound, min(req.AutoBoundCap, res.RecommendedMinBound))
		res.AutoBumpedBound = res.EffectiveBound > req.MaxBound
	}
	var s *schema.Schema
	if req.Schema != nil {
		s = &schema.Schema{Tables: slices.Clone(req.Schema.Tables), Constraints: slices.Clone(req.Schema.Constraints)}
		for i := range s.Tables {
			s.Tables[i].Columns = slices.Clone(s.Tables[i].Columns)
		}
		if err := s.Normalize(); err != nil {
			res.block(pageIssue("schema", frontend.CodeMissingSchema, frontend.CategorySchema, err.Error()))
			return
		}
	} else {
		var warnings []string
		s, warnings, err = schema.ParseDDL(d, req.DDL)
		if err != nil {
			res.block(pageIssue("schema", frontend.CodeSyntaxError, frontend.CategorySchema, err.Error()))
			return
		}
		for _, w := range warnings {
			res.Caveats = append(res.Caveats, frontend.Issue{Code: frontend.CodeMissingConstraints,
				Query: "schema", Severity: frontend.SeverityCaveat, Category: frontend.CategoryLimitation, Message: w})
		}
	}
	var queries []pageQuery
	for _, q := range []struct{ id, sql string }{{"q_offset", req.QOffset}, {"q_keyset", req.QKeyset}, {"q_first", req.QFirst}} {
		if q.id == "q_first" && strings.TrimSpace(q.sql) == "" {
			queries = append(queries, queries[0])
			break
		}
		// Infer parameter types separately: $1 in the offset template may
		// be a LIMIT, while $1 in the keyset template may be a timestamp.
		pair := frontend.AnalyzePair(d, q.sql, q.sql, s, frontend.AnalyzeOptions{MaxBound: res.EffectiveBound})
		if issues := pair.BlockingIssues(); len(issues) > 0 {
			issue := issues[0]
			issue.Query = q.id
			res.block(&issue)
			return
		}
		if !pair.CanVerify() {
			res.block(pageIssue(q.id, frontend.CodeUnsupportedExpr, frontend.CategoryUnsupported, "could not lower pagination query"))
			return
		}
		for _, issue := range pair.Caveats() {
			if issue.Code != frontend.CodeOrderByTiesCaveat && issue.Code != frontend.CodeSmallScopeThreshold {
				issue.Query = q.id
				res.Caveats = append(res.Caveats, issue)
			}
		}
		page, issue := parsePageQuery(q.id, pair.Q1.IR, s, req.PageSize)
		if issue != nil {
			res.block(issue)
			return
		}
		if len(queries) > 0 {
			base := queries[0].rows.OutputAttrs()
			attrs := page.rows.OutputAttrs()
			if len(base) != len(attrs) {
				res.block(pageIssue(q.id, frontend.CodeColumnCountMismatch, frontend.CategorySemantics, "page projections have different widths"))
				return
			}
			for i := range base {
				if base[i].Type != attrs[i].Type {
					res.block(pageIssue(q.id, "PAGE_TYPE_MISMATCH", frontend.CategorySemantics, "page projections must have matching types"))
					return
				}
			}
		}
		queries = append(queries, page)
	}
	base, next, first := queries[0], queries[1], queries[2]
	cursor, issue := bindPageCursor(req, base, first, next)
	if issue != nil {
		res.block(issue)
		return
	}

	res.Method = "bounded_pagination"
	eng := smt.NewEngine(req.Z3Binary)
	for page := 1; page <= req.MaxPages; page++ {
		offset := (page - 1) * req.PageSize
		if offset > res.EffectiveBound {
			break // a full preceding page is impossible on a single-table scan
		}
		record := PaginationPage{Page: page, Offset: offset, Verdict: VerdictEquivalentBounded}
		if page == 1 && base.rows == first.rows {
			record.Verdict = VerdictEquivalent
			res.Pages = append(res.Pages, record)
			continue
		}
		left, right := pageSlice(base.rows, 0, req.PageSize), pageSlice(first.rows, 0, req.PageSize)
		if page > 1 {
			guard := pageGuard(base.rows, cursor, offset)
			// Attach the same prefix to both sides for a replayable trace.
			// Ordered equality cancels the prefix, so a mismatch cannot
			// disappear across page boundaries.
			left = guardedPage(guard, pageSlice(base.rows, 0, offset+req.PageSize))
			right = guardedPage(guard, &ir.SetOp{
				Op: ir.SetUnionAll, Attrs: base.rows.OutputAttrs(),
				Left: pageSlice(base.rows, 0, offset), Right: pageSlice(next.rows, 0, req.PageSize),
			})
		}
		// VerifyAtBound includes all table cardinalities from zero through N.
		out := eng.VerifyAtBound(ctx, smt.VerifyRequest{
			Dialect: d, Schema: s, Q1: left, Q2: right, Bound: res.EffectiveBound,
			UseListSemantics: true, StrictNumeric: req.StrictNumeric, CheckOverflow: req.CheckOverflow, Timeout: req.TimeoutPerN,
		})
		record.ElapsedMS = out.Elapsed.Milliseconds()
		switch out.Status {
		case smt.StatusUnsat:
			res.Pages = append(res.Pages, record)
		case smt.StatusSat:
			record.Verdict = VerdictNotEquivalent
			res.Pages = append(res.Pages, record)
			res.Verdict, res.NextAction = VerdictNotEquivalent, ActionFixFromCounterex
			res.FailingPage, res.Counterexample = page, out.Counterexample
			res.describeDifference(cursor, base.order, offset)
			return
		default:
			record.Verdict = VerdictUnknown
			res.Pages = append(res.Pages, record)
			res.Verdict, res.NextAction = VerdictUnknown, ActionRetryOrFallback
			res.Summary = fmt.Sprintf("Page %d: solver returned %s: %s", page, out.Status, out.ErrMsg)
			return
		}
	}
	if res.EffectiveBound < res.RecommendedMinBound {
		res.Verdict, res.NextAction = VerdictUnknown, ActionRetryOrFallback
		res.Summary = fmt.Sprintf("Bound %d cannot exercise a nonempty page %d; increase max_bound to at least %d.",
			res.EffectiveBound, req.MaxPages, res.RecommendedMinBound)
		return
	}
	if len(cursor) != len(base.order) {
		res.block(pageIssue("q_keyset", "INCOMPLETE_CURSOR", frontend.CategoryUnsupported,
			"include all ORDER BY tie-breakers in cursor_columns to guarantee advancement"))
		return
	}
	res.Verdict = VerdictEquivalentBounded
	res.VerifiedBound = res.EffectiveBound
	res.Summary = fmt.Sprintf("Ordered offset and cursor pages agree through page %d (size %d, fixed snapshot, up to %d rows per table).",
		req.MaxPages, req.PageSize, res.EffectiveBound)
	return
}

func (r *PaginationResult) describeDifference(cursor []pageCursor, order []int, offset int) {
	ce := r.Counterexample
	// Runtime errors have no output rows; the successful side supplies
	// the common history in that case.
	for _, result := range []*smt.QueryOutput{&ce.Q1Result, &ce.Q2Result} {
		if len(result.Rows) >= offset {
			r.PreviousRows = result.Rows[:offset]
			result.Rows = result.Rows[offset:]
		}
	}
	key := func(row []any) []any {
		var values []any
		for _, c := range cursor {
			values = append(values, row[c.index])
		}
		return values
	}
	if offset > 0 && len(r.PreviousRows) == offset {
		r.Cursor = key(r.PreviousRows[offset-1])
	}
	if ce.Q1Error != ce.Q2Error {
		r.Summary = fmt.Sprintf("Page %d: %s", r.FailingPage, ce.DiffSummary)
		return
	}
	expected, actual := ce.Q1Result.Rows, ce.Q2Result.Rows
	if len(actual) > 0 {
		r.NextCursor = key(actual[len(actual)-1])
		r.CursorStalled = slices.Equal(r.Cursor, r.NextCursor)
	}
	// Identify a row by the total reference order, not by mutable payload
	// fields: a projection error is neither a gap nor a duplicate.
	index := func(rows [][]any, want []any) int {
		return slices.IndexFunc(rows, func(row []any) bool {
			for _, col := range order {
				if row[col] != want[col] {
					return false
				}
			}
			return true
		})
	}
	last := -1
	for i, row := range actual {
		previous := index(r.PreviousRows, row)
		if previous >= 0 || index(actual[:i], row) >= 0 {
			r.Duplicate = true
		}
		if i == len(actual)-1 && previous >= 0 && previous < offset-1 {
			r.CursorRegressed = true
		}
		if pos := index(expected, row); pos >= 0 {
			if pos < last {
				r.OrderMismatch = true
			}
			last = pos
		}
	}
	for _, row := range expected {
		if index(actual, row) < 0 {
			r.Gap = true
		}
	}
	reason := "ordered rows differ"
	if r.Duplicate {
		reason = "duplicate row"
	} else if r.Gap {
		reason = "gap in page"
	}
	if r.CursorStalled {
		reason += "; cursor did not advance"
	} else if r.CursorRegressed {
		reason += "; cursor moved backwards"
	}
	ce.DiffSummary = fmt.Sprintf("Page %d: %s (offset returned %d rows, cursor returned %d).", r.FailingPage, reason, len(expected), len(actual))
	r.Summary = ce.DiffSummary
}
