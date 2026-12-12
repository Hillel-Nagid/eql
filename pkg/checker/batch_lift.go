package checker

import (
	"context"
	"fmt"
	"regexp"
	"strings"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
)

var batchLiteral = regexp.MustCompile(`(?i)^(?:NULL|TRUE|FALSE|[-+]?[0-9]+(?:\.[0-9]+)?|'(?:[^'\\]|'')*')$`)

func (p *batchPlan) prepareConsumption() *Result {
	if p.ItemMode == BatchModeAllRows && (p.itemOrdered || p.StrictOrderBy && p.batchOrdered) {
		p.Ordered = true
	}
	if p.Ordered && (!p.itemOrdered || !p.batchOrdered) {
		return p.problem("batch", fmt.Errorf("ordered collections require ORDER BY in both q_per_item and q_batch"))
	}
	if (p.Grouping == "first" || p.Grouping == "last") && !p.batchOrdered {
		return p.problem("q_batch", fmt.Errorf("%s grouping requires q_batch ORDER BY", p.Grouping))
	}
	if p.ValidateDSN != "" && (p.Ordered || p.Grouping == "first" || p.Grouping == "last" || p.ChunkSize > 0 || p.ItemMode == BatchModeFirstRow) {
		r := p.blocked([]frontend.Issue{{Code: frontend.CodeUnsupportedOperator, Severity: frontend.SeverityBlocking,
			Category: frontend.CategoryUnsupported, Query: "batch",
			Message: "live validation cannot replay application-side row numbering or chunk boundaries"}})
		return &r
	}
	def := p.MissingKeyDefault
	if def != "" && !strings.EqualFold(def, "EMPTY_SET") {
		if !batchLiteral.MatchString(def) {
			return p.problem("batch", fmt.Errorf("missing_key_default must be a SQL literal or EMPTY_SET"))
		}
		if p.ItemMode == BatchModeExistsBool && !strings.EqualFold(def, "FALSE") || p.ItemMode != BatchModeExistsBool && p.ItemMode != BatchModeScalarValue && !strings.EqualFold(def, "NULL") {
			return p.problem("batch", fmt.Errorf("invalid missing_key_default for mode %s", p.ItemMode))
		}
	}
	return nil
}

// Each chunk executes the whole query, including global LIMIT, aggregation and
// window operations. Concatenate the streams in chunk order *before* grouping:
// a repeated parent in different chunks can produce duplicate batch results.
func (p *batchPlan) batchStream() string {
	if p.ChunkSize == 0 {
		return p.batch
	}
	div := "/"
	if p.Dialect == dialect.MySQL {
		div = "DIV"
	}
	return fmt.Sprintf(`WITH _eql_full AS (
		SELECT *, (_eql_id - 1) %s %d AS _eql_chunk FROM _eql_keys
	), _eql_pages AS (
		SELECT DISTINCT _eql_chunk FROM _eql_full ORDER BY _eql_chunk
	)
	SELECT _eql_page.* FROM _eql_pages AS _eql_c JOIN LATERAL (SELECT * FROM (
		WITH _eql_keys AS (SELECT * FROM _eql_full WHERE _eql_full._eql_chunk = _eql_c._eql_chunk)
		%s
	) AS _eql_chunk_result) AS _eql_page ON TRUE`, div, p.ChunkSize, p.batchSQL())
}

// The SMT interpreter preserves the sequence of a sorted input, including
// hidden ORDER BY columns. ROW_NUMBER with no additional sort captures its
// application-visible position. This is an internal encoding, not executable
// SQL for live validation (a DB may reorder derived tables).
func (p *batchPlan) observations(stream string) (string, string) {
	const source = " FROM _eql_keys AS _eql_p "
	if p.ItemMode == BatchModeExistsBool {
		return p.parents + "SELECT _eql_p.*, EXISTS (" + p.item + ")" + source,
			p.parents + "SELECT _eql_p.*, EXISTS (SELECT 1 FROM (" + stream + ") AS _eql_b WHERE " + p.join + ")" + source
	}
	join := "JOIN "
	if p.ItemMode == BatchModeScalarValue && !strings.EqualFold(p.MissingKeyDefault, "EMPTY_SET") {
		join = "LEFT JOIN "
	}
	left := "SELECT _eql_p.*, _eql_i.*"
	right := "SELECT _eql_p.*"
	values := append([]string(nil), p.values...)
	extra := ""
	if p.ItemMode == BatchModeScalarValue && join == "LEFT JOIN " && p.MissingKeyDefault != "" && !strings.EqualFold(p.MissingKeyDefault, "NULL") {
		// A NULL payload is still a present result, even for a NULL key.
		extra += ", 1 AS _eql_present"
		values[0] = "CASE WHEN _eql_b._eql_present IS NULL THEN " + p.MissingKeyDefault + " ELSE " + values[0] + " END"
	}
	right += ", " + strings.Join(values, ", ")
	leftLimit, rightLimit := p.TopK, p.TopK
	if p.ItemMode == BatchModeFirstRow {
		leftLimit = 1
	}
	if p.Grouping == "first" || p.Grouping == "last" {
		rightLimit = 1
	}
	if p.Ordered || leftLimit > 0 {
		left += ", ROW_NUMBER() OVER (PARTITION BY _eql_p._eql_id) AS _eql_pos"
		if p.Grouping == "last" {
			right += ", 1"
		} else {
			right += ", _eql_b._eql_pos"
		}
	}
	if p.Ordered || leftLimit > 0 || rightLimit > 0 {
		extra += ", ROW_NUMBER() OVER (PARTITION BY " + p.keyRefs + ") AS _eql_pos"
		if p.Grouping == "last" {
			extra += ", COUNT(*) OVER (PARTITION BY " + p.keyRefs + ") AS _eql_count"
		}
	}
	left += source + join + "LATERAL (" + p.item + ") AS _eql_i ON TRUE"
	if leftLimit > 0 {
		left = fmt.Sprintf("SELECT * FROM (%s) AS _eql_left WHERE _eql_pos <= %d", left, leftLimit)
	}
	if extra != "" {
		stream = "SELECT _eql_b.*" + extra + " FROM (" + stream + ") AS _eql_b"
	}
	right += source + join + "(" + stream + ") AS _eql_b ON " + p.join
	if p.Grouping == "last" {
		right += " AND _eql_b._eql_pos = _eql_b._eql_count"
	} else if rightLimit > 0 {
		right += fmt.Sprintf(" AND _eql_b._eql_pos <= %d", rightLimit)
	}
	return p.parents + left, p.parents + right
}

func (p *batchPlan) run(ctx context.Context) (res Result) {
	stream := p.batchStream()
	main := p.check
	main.Q1, main.Q2 = p.observations(stream)
	// The synthetic row-number predicates are not SQL LIMITs. Account for
	// them explicitly so a run confined to one chunk, or at most K children,
	// isn't mistaken for coverage across the boundary.
	recommended := max(p.TopK, p.ChunkSize) + 1
	if p.ItemMode == BatchModeFirstRow || p.Grouping != "group_by" || p.Ordered {
		recommended = max(recommended, 2)
	}
	if main.AutoBound {
		main.MaxBound = max(main.MaxBound, min(recommended, DefaultAutoBoundCap))
	}
	defer func() {
		res.RequestedBound = p.MaxBound
		res.RecommendedMinBound = max(res.RecommendedMinBound, recommended)
		if main.MaxBound > p.MaxBound {
			res.AutoBumpedBound = true
		}
		if res.Verdict == VerdictEquivalentBounded && res.VerifiedBound < recommended {
			res.Caveats = append(res.Caveats, frontend.Issue{
				Code: frontend.CodeSmallScopeThreshold, Severity: frontend.SeverityCaveat,
				Category: frontend.CategoryLimitation, Query: "batch", Feature: "BATCH_BOUND",
				Message: fmt.Sprintf("checking batch order, top-k or chunk boundaries may require at least %d rows", recommended),
			})
		}
	}()
	dup := main
	dup.MaxBound = max(2, main.MaxBound)
	if main.AutoBound {
		pair := frontend.AnalyzePair(main.Dialect, main.Q1, main.Q2, main.Schema, frontend.AnalyzeOptions{MaxBound: main.MaxBound})
		dup.MaxBound = max(dup.MaxBound, min(pair.RecommendedMinBound, DefaultAutoBoundCap))
	}
	dup.Q2 = p.parents + "SELECT 1 FROM _eql_keys WHERE 1 = 0"
	if p.Grouping == "key_by" {
		// Semi-join instead of JOIN: visiting a parent twice must not turn a
		// single map entry into a duplicate-key counterexample.
		dup.Q1 = p.parents + "SELECT 1 FROM (" + stream + ") AS _eql_b WHERE EXISTS (SELECT 1 FROM _eql_keys AS _eql_p WHERE " + p.join + ") GROUP BY " + p.keyRefs + " HAVING COUNT(*) > 1"
		if r := Check(ctx, dup); r.Verdict != VerdictEquivalent && r.Verdict != VerdictEquivalentBounded {
			if r.Verdict == VerdictNotEquivalent {
				r.Summary = "NOT_EQUIVALENT: q_batch can emit duplicate rows for the same parent key (map overwrite)"
				if r.Counterexample != nil {
					r.Counterexample.DiffSummary = r.Summary
				}
			} else {
				r.Summary = "q_batch uniqueness check inconclusive: " + r.Summary
			}
			return r
		}
	}
	if p.ItemMode == BatchModeScalarValue || p.ItemMode == BatchModeFirstRow && !p.itemOrdered {
		dup.Q1 = p.parents + "SELECT 1 FROM _eql_keys AS _eql_p JOIN LATERAL (" + p.item + ") AS _eql_i ON TRUE GROUP BY _eql_p._eql_id HAVING COUNT(*) > 1"
		if r := Check(ctx, dup); r.Verdict != VerdictEquivalent && r.Verdict != VerdictEquivalentBounded {
			if r.Verdict == VerdictNotEquivalent {
				return p.invalid("q_per_item", "q_per_item may return multiple rows; scalar_value needs a single result and first_row needs ORDER BY")
			}
			r.Summary = "q_per_item uniqueness check inconclusive: " + r.Summary
			return r
		}
	}
	return Check(ctx, main)
}
