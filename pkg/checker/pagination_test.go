package checker

import (
	"context"
	"slices"
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
)

func samplePagination() PaginationRequest {
	return PaginationRequest{
		Dialect:       dialect.Postgres,
		DDL:           `CREATE TABLE posts (id INT PRIMARY KEY, score INT NOT NULL);`,
		QOffset:       `SELECT id, score FROM posts ORDER BY id LIMIT $1 OFFSET $2`,
		QKeyset:       `SELECT id, score FROM posts WHERE id > $1 ORDER BY id LIMIT $2`,
		CursorColumns: []string{"id"},
		PageSize:      1,
		MaxPages:      3,
		MaxBound:      3,
	}
}

func TestPaginationMultiPage(t *testing.T) {
	skipIfNoZ3(t)
	req := samplePagination()
	res := CheckPagination(context.Background(), req)
	if res.Verdict != VerdictEquivalentBounded || res.NextAction != ActionDifferentialTest ||
		len(res.Pages) != 3 || res.VerifiedBound != 3 || res.Semantics != "list" ||
		res.SafeToAutoAccept || res.Scope != "pagination" || res.Coverage != "bounded" {
		t.Fatalf("expected three verified pages, got %+v", res)
	}
	// A first-row cursor cannot have any predecessor; only page three can
	// expose this erroneous predicate returning an already-emitted row.
	req.QKeyset = `SELECT id, score FROM posts WHERE id <> $1 ORDER BY id`
	res = CheckPagination(context.Background(), req)
	if res.Verdict != VerdictNotEquivalent || res.FailingPage != 3 || !res.Duplicate || !res.CursorRegressed || len(res.PreviousRows) != 2 {
		t.Fatalf("expected an earlier duplicate only on page 3, got %+v", res)
	}
	if res.Cursor[0] != res.PreviousRows[1][0] || !slices.Equal(res.Counterexample.Q2Result.Rows[0], res.PreviousRows[0]) {
		t.Fatalf("wrong cursor or prefix: %+v", res)
	}
}

func TestPaginationCompositeCursor(t *testing.T) {
	skipIfNoZ3(t)
	req := samplePagination()
	req.PageSize, req.MaxPages = 2, 2
	req.QOffset = `SELECT id, score FROM posts p ORDER BY p.score DESC, p.id ASC LIMIT 2 OFFSET :skip`
	req.QFirst = `SELECT id, score FROM posts ORDER BY score DESC, id ASC LIMIT 2`
	req.QKeyset = `SELECT id, score FROM posts
		WHERE score < :last_score OR (score = :last_score AND id > :last_id)
		ORDER BY score DESC, id ASC LIMIT :size`
	req.CursorColumns, req.CursorParams = []string{"score", "id"}, []string{":last_score", ":last_id"}
	res := CheckPagination(context.Background(), req)
	if res.Verdict != VerdictEquivalentBounded {
		t.Fatalf("valid mixed-direction cursor: %+v", res)
	}
	req.QKeyset = `SELECT id, score FROM posts WHERE score < :last_score ORDER BY score DESC, id ASC`
	res = CheckPagination(context.Background(), req)
	if res.Verdict != VerdictNotEquivalent || !res.Gap || res.FailingPage != 2 || len(res.Cursor) != 2 {
		t.Fatalf("expected skipped tie on page 2: %+v", res)
	}
	if res.Cursor[0] != res.Counterexample.Q1Result.Rows[0][1] || res.Cursor[1] != res.PreviousRows[1][0] {
		t.Fatalf("expected last row's score and ID, got %+v", res)
	}
}

func TestPaginationDuplicateAtEnd(t *testing.T) {
	skipIfNoZ3(t)
	req := samplePagination()
	req.QKeyset = `SELECT id, score FROM posts WHERE id >= $1 ORDER BY id`
	req.MaxBound = 1 // the second page should be empty; still catch a non-advancing cursor
	res := CheckPagination(context.Background(), req)
	if res.Verdict != VerdictNotEquivalent || !res.Duplicate || !res.CursorStalled ||
		res.FailingPage != 2 || len(res.Counterexample.Q1Result.Rows) != 0 || len(res.Counterexample.Q2Result.Rows) != 1 {
		t.Fatalf("expected a duplicate on an empty final page: %+v", res)
	}
}

func TestPaginationTupleCursor(t *testing.T) {
	skipIfNoZ3(t)
	req := samplePagination()
	req.DDL = `CREATE TABLE posts (id BIGINT PRIMARY KEY, created_at TIMESTAMP NOT NULL)`
	req.QOffset = `SELECT id, created_at FROM posts ORDER BY created_at DESC, id DESC LIMIT $1 OFFSET $2`
	req.QKeyset = `SELECT id, created_at FROM posts WHERE (created_at, id) < ($1, $2)
		ORDER BY created_at DESC, id DESC LIMIT $3`
	req.CursorColumns = []string{"created_at", "id"}
	res := CheckPagination(context.Background(), req)
	if res.Verdict != VerdictEquivalentBounded {
		t.Fatalf("timestamp tuple cursor: %+v", res)
	}
}

func TestPaginationRuntimeErrorOnReachableContinuation(t *testing.T) {
	skipIfNoZ3(t)
	req := samplePagination()
	req.QKeyset = `SELECT id, score / ($1 - $1) AS score FROM posts WHERE id > $1 ORDER BY id`
	res := CheckPagination(context.Background(), req)
	if res.Verdict != VerdictNotEquivalent || res.FailingPage != 2 || res.Counterexample.Q2Error == "" ||
		res.CounterexampleState != "symbolic" || len(res.Cursor) != 1 {
		t.Fatalf("expected a runtime error on the second page: %+v", res)
	}
	req.QOffset = `SELECT id, score FROM posts WHERE FALSE ORDER BY id`
	res = CheckPagination(context.Background(), req)
	if res.Verdict != VerdictEquivalentBounded {
		t.Fatalf("no cursor is emitted by the empty reference: %+v", res)
	}
}

func TestPaginationOrdering(t *testing.T) {
	skipIfNoZ3(t)
	req := samplePagination()
	req.PageSize, req.MaxPages = 2, 2
	req.QFirst = `SELECT id, score FROM posts ORDER BY id DESC`
	res := CheckPagination(context.Background(), req)
	if res.Verdict != VerdictNotEquivalent || res.FailingPage != 1 || len(res.Pages) != 1 {
		t.Fatalf("expected order mismatch on page 1, got %+v", res)
	}
	req.QFirst = ""
	req.MaxBound = 4
	req.QKeyset = `SELECT id, score FROM posts WHERE id > $1 ORDER BY id DESC`
	res = CheckPagination(context.Background(), req)
	if res.Verdict != VerdictNotEquivalent || res.FailingPage != 2 || res.Gap || res.Duplicate || !res.OrderMismatch {
		t.Fatalf("expected pure ordering mismatch, got %+v", res)
	}
	req.QKeyset = `SELECT id, score+1 AS score FROM posts WHERE id > $1 ORDER BY id`
	res = CheckPagination(context.Background(), req)
	if res.Verdict != VerdictNotEquivalent || res.Gap || res.Duplicate || res.OrderMismatch {
		t.Fatalf("wrong payload, not a gap or a duplicate: %+v", res)
	}
}

func TestPaginationNullableKey(t *testing.T) {
	skipIfNoZ3(t)
	req := samplePagination()
	req.DDL = `CREATE TABLE posts (id INT PRIMARY KEY, score INT);`
	req.QOffset = `SELECT id, score FROM posts ORDER BY score NULLS LAST, id`
	req.QKeyset = `SELECT id, score FROM posts WHERE score > $1 OR (score = $1 AND id > $2)
		ORDER BY score NULLS LAST, id`
	req.CursorColumns = []string{"score", "id"}
	res := CheckPagination(context.Background(), req)
	if res.Verdict != VerdictNotEquivalent || !res.Gap {
		t.Fatalf("ordinary inequality should miss NULLs: %+v", res)
	}
	req.QKeyset = `SELECT id, score FROM posts WHERE score > $1 OR ($1 IS NOT NULL AND score IS NULL)
		OR (score IS NOT DISTINCT FROM $1 AND id > $2) ORDER BY score NULLS LAST, id`
	res = CheckPagination(context.Background(), req)
	if res.Verdict != VerdictEquivalentBounded {
		t.Fatalf("explicit NULL handling should succeed: %+v", res)
	}
}

func TestPaginationMySQL(t *testing.T) {
	skipIfNoZ3(t)
	req := samplePagination()
	req.Dialect = dialect.MySQL
	req.QOffset = `SELECT id, score FROM posts WHERE score = ? ORDER BY id LIMIT ?, ?`
	req.QKeyset = `SELECT id, score FROM posts WHERE score = ? AND id > ? ORDER BY id LIMIT ?`
	req.CursorParams = []string{"$2"}
	res := CheckPagination(context.Background(), req)
	if res.Verdict != VerdictEquivalentBounded {
		t.Fatalf("MySQL positional pagination: %+v", res)
	}
}

func TestPaginationScopeAndFailures(t *testing.T) {
	skipIfNoZ3(t)
	req := samplePagination()
	req.MaxBound = 2
	res := CheckPagination(context.Background(), req)
	if res.Verdict != VerdictUnknown || res.RecommendedMinBound != 3 {
		t.Fatalf("last page unreachable: %+v", res)
	}
	req.AutoBound = true
	res = CheckPagination(context.Background(), req)
	if res.Verdict != VerdictEquivalentBounded || !res.AutoBumpedBound {
		t.Fatalf("expected auto-bound: %+v", res)
	}
	req.Z3Binary = "/missing/z3"
	res = CheckPagination(context.Background(), req)
	if res.Verdict != VerdictUnknown || res.VerifiedBound != 0 || len(res.Pages) != 2 {
		t.Fatalf("missing solver should stop traversal: %+v", res)
	}
}

func TestPaginationRejectsUnsoundInputs(t *testing.T) {
	for _, tc := range []struct {
		name string
		edit func(*PaginationRequest)
		code frontend.DiagnosticCode
	}{
		{"missing order", func(r *PaginationRequest) { r.QOffset = `SELECT id, score FROM posts` }, frontend.CodeLimitWithoutOrderBy},
		{"missing tie-breaker", func(r *PaginationRequest) { r.QOffset = `SELECT id, score FROM posts ORDER BY score` }, frontend.CodeOrderByTiesCaveat},
		{"nullable unique", func(r *PaginationRequest) { r.DDL = `CREATE TABLE posts (id INT UNIQUE, score INT);` }, frontend.CodeOrderByTiesCaveat},
		{"missing cursor column", func(r *PaginationRequest) { r.CursorColumns = []string{"unknown"} }, "INVALID_CURSOR"},
		{"misspelled cursor", func(r *PaginationRequest) { r.CursorParams = []string{":other"} }, "INVALID_CURSOR"},
		{"reused param", func(r *PaginationRequest) {
			r.QOffset = `SELECT id, score FROM posts WHERE score = $1 ORDER BY id`
		}, "INVALID_CURSOR"},
		{"page count", func(r *PaginationRequest) { r.MaxPages = 1 }, "INVALID_PAGE_RANGE"},
		{"page size", func(r *PaginationRequest) { r.PageSize = 0 }, "INVALID_PAGE_RANGE"},
		{"wrong limit", func(r *PaginationRequest) { r.QKeyset = `SELECT id, score FROM posts ORDER BY id LIMIT 2` }, "PAGE_SIZE_MISMATCH"},
		{"bad projection", func(r *PaginationRequest) { r.QFirst = `SELECT id FROM posts ORDER BY id` }, frontend.CodeColumnCountMismatch},
		{"inconsistent limit", func(r *PaginationRequest) {
			r.QOffset = `SELECT id, score FROM posts ORDER BY id LIMIT $1 OFFSET $1`
		}, frontend.CodeUnsupportedExpr},
	} {
		t.Run(tc.name, func(t *testing.T) {
			req := samplePagination()
			tc.edit(&req)
			res := CheckPagination(context.Background(), req)
			if (res.Verdict != VerdictInvalidQuery && res.Verdict != VerdictUnsupported) ||
				len(res.BlockingIssues) == 0 || res.BlockingIssues[0].Code != tc.code {
				t.Fatalf("expected %s: %+v", tc.code, res)
			}
		})
	}
}
