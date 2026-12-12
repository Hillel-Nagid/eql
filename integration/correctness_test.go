package integration_test

import (
	"database/sql"
	"errors"
	"fmt"
	"slices"
	"strings"
	"testing"

	"eql/pkg/checker"
	"eql/pkg/dialect"
	"eql/pkg/frontend"
)

const (
	itemsDDL = `CREATE TABLE items (id INT PRIMARY KEY, grp INT, amount INT)`
	tagsDDL  = `CREATE TABLE tags (tag_id INT PRIMARY KEY, grp INT)`
	bound    = 3
)

// Sweep both table cardinalities independently, including empty inputs.
// Rotate the nullable columns to vary ties, matches, signs and NULL positions.
// Every database is within the exact per-table bound passed to Check.
func load(t *testing.T, conn *sql.Conn, n, m int) {
	t.Helper()
	exec(t, conn, "DELETE FROM items")
	exec(t, conn, "DELETE FROM tags")
	groups := []string{"1", "1", "2", "NULL"}
	amounts := []string{"-3", "0", "5", "NULL", "2147483647"}
	var items, tags []string
	for i := range n {
		grp := groups[(i+m%3)%len(groups)]
		amount := amounts[(i+m)%len(amounts)]
		items = append(items, fmt.Sprintf("(%d,%s,%s)", i+1, grp, amount))
	}
	tagGroups := []string{"1", "1", "NULL"}
	for j := range m {
		grp := tagGroups[j%len(tagGroups)]
		tags = append(tags, fmt.Sprintf("(%d,%s)", j+1, grp))
	}
	if n > 0 {
		exec(t, conn, "INSERT INTO items VALUES "+strings.Join(items, ","))
	}
	if m > 0 {
		exec(t, conn, "INSERT INTO tags VALUES "+strings.Join(tags, ","))
	}
}

type rewrite struct {
	name, original, candidate string
	ordered                   bool
	equivalent                bool   // known-good control, not a mutation
	changedWidth              bool   // mismatched SELECT * must be caught statically
	pgError                   string // only this SQLSTATE is a valid witness for the original
}

func TestContinuousCorrectness(t *testing.T) {
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		t.Run(string(d), func(t *testing.T) {
			conn := isolatedDB(t, d)
			exec(t, conn, itemsDDL)
			exec(t, conn, tagsDDL)
			for _, r := range rewrites(d) {
				t.Run(r.name, func(t *testing.T) {
					checkRewrite(t, conn, d, r)
				})
			}
		})
	}
}

func liveWitness(t *testing.T, conn *sql.Conn, d dialect.Dialect, r rewrite) string {
	t.Helper()
	// Require a real, reproducible witness for every mutant. Conversely,
	// every generated instance must agree for a positive control.
	for n := 0; n <= bound; n++ {
		for m := 0; m <= bound; m++ {
			load(t, conn, n, m)
			left, leftErr := query(t, conn, r.original, r.ordered)
			right, rightErr := query(t, conn, r.candidate, r.ordered)
			if rightErr != nil {
				t.Fatalf("%s: %v", r.candidate, rightErr)
			}
			if leftErr != nil {
				var state interface{ SQLState() string }
				if d != dialect.Postgres || r.pgError == "" || !errors.As(leftErr, &state) || state.SQLState() != r.pgError {
					t.Fatalf("%s: %v", r.original, leftErr)
				}
				return fmt.Sprintf("load(%d,%d): %v vs %v", n, m, leftErr, right)
			}
			if !slices.Equal(left, right) {
				if d == dialect.Postgres && r.pgError != "" {
					t.Fatalf("unexpected row mismatch instead of SQLSTATE %s: %v vs %v", r.pgError, left, right)
				}
				return fmt.Sprintf("load(%d,%d): %v vs %v", n, m, left, right)
			}
		}
	}
	return ""
}

func checkRewrite(t *testing.T, conn *sql.Conn, d dialect.Dialect, r rewrite) {
	t.Helper()
	witness := liveWitness(t, conn, d, r)
	if r.equivalent && witness != "" {
		t.Fatalf("control differs on live DB: %s", witness)
	}
	if !r.equivalent && witness == "" {
		t.Fatal("generated data did not distinguish the mutation")
	}
	res := checker.Check(t.Context(), checker.Request{
		Dialect: d, DDL: itemsDDL + ";" + tagsDDL + ";",
		Q1: r.original, Q2: r.candidate, MaxBound: bound,
		StrictNumeric: r.pgError != "", CheckOverflow: r.pgError != "",
	})
	equal := res.Verdict == checker.VerdictEquivalent || res.Verdict == checker.VerdictEquivalentBounded
	if r.equivalent {
		if !equal || (res.Verdict == checker.VerdictEquivalentBounded && res.VerifiedBound < bound) {
			t.Fatalf("control not verified: %s: %s", res.Verdict, res.Summary)
		}
	} else {
		if equal || res.NextAction == checker.ActionAcceptRewrite {
			t.Fatalf("false approval (%s, %s): %s\n%s\n%s", res.Verdict, res.Method, witness, r.original, r.candidate)
		}
		if r.changedWidth {
			if res.Verdict != checker.VerdictInvalidQuery || !slices.ContainsFunc(res.BlockingIssues, func(i frontend.Issue) bool {
				return i.Code == frontend.CodeColumnCountMismatch
			}) {
				t.Fatalf("expected a width mismatch (%s), got %s: %s", witness, res.Verdict, res.Summary)
			}
			return
		}
		if res.Verdict != checker.VerdictNotEquivalent || res.Counterexample == nil {
			t.Fatalf("expected a counterexample for supported mutation (%s), got %s: %s", witness, res.Verdict, res.Summary)
		}
	}
	wantSemantics := "bag"
	if r.ordered {
		wantSemantics = "list"
	}
	if res.Semantics != wantSemantics {
		t.Fatalf("expected %s semantics, got %s", wantSemantics, res.Semantics)
	}
}

func rewrites(d dialect.Dialect) []rewrite {
	const semiJoin = `SELECT id FROM items WHERE grp IN (SELECT grp FROM tags)`
	const page = `SELECT id FROM items ORDER BY amount, id LIMIT 2 OFFSET 1`
	cases := []rewrite{
		{
			name: "join/distinct_semijoin", equivalent: true,
			original:  semiJoin,
			candidate: `SELECT DISTINCT i.id FROM items i JOIN tags t ON i.grp = t.grp`,
		},
		{
			name:      "join/drop_distinct",
			original:  semiJoin,
			candidate: `SELECT i.id FROM items i JOIN tags t ON i.grp = t.grp`,
		},
		{
			name:      "join/move_outer_filter",
			original:  `SELECT i.id FROM items i LEFT JOIN tags t ON t.grp = i.grp AND t.tag_id > 1`,
			candidate: `SELECT i.id FROM items i LEFT JOIN tags t ON t.grp = i.grp WHERE t.tag_id > 1`,
		},
		{
			name: "join/using_star", changedWidth: true,
			original:  `SELECT * FROM items JOIN tags USING (grp)`,
			candidate: `SELECT * FROM items JOIN tags ON items.grp = tags.grp`,
		},
		{
			name: "join/natural_star", changedWidth: true,
			original:  `SELECT * FROM items NATURAL JOIN tags`,
			candidate: `SELECT * FROM items JOIN tags ON items.grp = tags.grp`,
		},
		{
			name: "window/count_nonnull_key", equivalent: true,
			original:  `SELECT id, COUNT(*) OVER (PARTITION BY grp) FROM items`,
			candidate: `SELECT id, COUNT(id) OVER (PARTITION BY grp) FROM items`,
		},
		{
			name:      "window/drop_named_partition",
			original:  `SELECT id, COUNT(*) OVER w FROM items WINDOW w AS (PARTITION BY grp)`,
			candidate: `SELECT id, COUNT(*) OVER () FROM items`,
		},
		{
			name:      "window/peer_rank",
			original:  `SELECT id, RANK() OVER (ORDER BY grp) FROM items`,
			candidate: `SELECT id, DENSE_RANK() OVER (ORDER BY grp) FROM items`,
		},
		{
			name:      "window/change_frame",
			original:  `SELECT id, SUM(amount) OVER (ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW) FROM items`,
			candidate: `SELECT id, SUM(amount) OVER (ORDER BY id ROWS BETWEEN CURRENT ROW AND 1 FOLLOWING) FROM items`,
		},
		{
			name:      "window/reverse_navigation",
			original:  `SELECT id, LAG(amount) OVER (ORDER BY id) FROM items`,
			candidate: `SELECT id, LEAD(amount) OVER (ORDER BY id) FROM items`,
		},
		{
			name: "nullable/coalesce", equivalent: true,
			original:  `SELECT id, COALESCE(amount, 0) FROM items`,
			candidate: `SELECT id, CASE WHEN amount IS NULL THEN 0 ELSE amount END FROM items`,
		},
		{
			name:      "nullable/not_in",
			original:  `SELECT id FROM items i WHERE NOT EXISTS (SELECT 1 FROM tags t WHERE t.grp = i.grp)`,
			candidate: `SELECT id FROM items WHERE grp NOT IN (SELECT grp FROM tags)`,
		},
		{
			name:      "nullable/count_star",
			original:  `SELECT COUNT(amount) FROM items`,
			candidate: `SELECT COUNT(*) FROM items`,
		},
		{
			name:      "nullable/ignore_null_in_all",
			original:  `SELECT id FROM items WHERE grp = ALL (SELECT grp FROM tags)`,
			candidate: `SELECT id FROM items WHERE grp = ALL (SELECT grp FROM tags WHERE grp IS NOT NULL)`,
		},
		{
			name: "arithmetic/commute", equivalent: true,
			original:  `SELECT amount + 0 FROM items`,
			candidate: `SELECT 0 + amount FROM items`,
		},
		{
			name:      "arithmetic/negative_remainder",
			original:  `SELECT id FROM items WHERE amount % 2 <> 0`,
			candidate: `SELECT id FROM items WHERE amount % 2 = 1`,
		},
		{
			name:      "arithmetic/last_decimal_digit",
			original:  `SELECT 1.000000000000000001 FROM items`,
			candidate: `SELECT 1.000000000000000002 FROM items`,
		},
		{
			name: "arithmetic/zero_divisor", equivalent: d == dialect.MySQL, pgError: "22012",
			original:  `SELECT 1 / amount FROM items`,
			candidate: `SELECT 1 / NULLIF(amount, 0) FROM items`,
		},
		{
			name: "arithmetic/intermediate_overflow", equivalent: d == dialect.MySQL, pgError: "22003",
			original:  `SELECT amount + 1 - 1 FROM items`,
			candidate: `SELECT amount FROM items`,
		},
		{
			name: "pagination/explicit_asc", ordered: true, equivalent: true,
			original:  page,
			candidate: `SELECT id FROM items ORDER BY amount ASC, id ASC LIMIT 2 OFFSET 1`,
		},
		{
			name: "pagination/drop_offset", ordered: true,
			original:  page,
			candidate: `SELECT id FROM items ORDER BY amount, id LIMIT 2`,
		},
		{
			name: "pagination/reverse_list", ordered: true,
			original:  `SELECT id FROM items ORDER BY id LIMIT 3`,
			candidate: `SELECT id FROM items ORDER BY id DESC LIMIT 3`,
		},
		{
			name: "pagination/shrink_page", ordered: true,
			original:  page,
			candidate: `SELECT id FROM items ORDER BY amount, id LIMIT 1 OFFSET 1`,
		},
		{
			name: "pagination/drop_cursor_tiebreaker", ordered: true,
			original:  `SELECT id FROM items WHERE (grp, id) > (1, 1) ORDER BY grp, id LIMIT 2`,
			candidate: `SELECT id FROM items WHERE grp > 1 ORDER BY grp, id LIMIT 2`,
		},
	}
	if d == dialect.Postgres {
		cases = append(cases, rewrite{
			name:      "arithmetic/integer_vs_numeric_division",
			original:  `SELECT id FROM items WHERE amount / 2 = 2`,
			candidate: `SELECT id FROM items WHERE amount / 2.0 = 2`,
		})
	} else {
		cases = append(cases, rewrite{
			name:      "arithmetic/integer_vs_decimal_division",
			original:  `SELECT id FROM items WHERE amount DIV 2 = 2`,
			candidate: `SELECT id FROM items WHERE amount / 2 = 2`,
		})
	}
	return cases
}
