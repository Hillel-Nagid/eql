package checker

import (
	"context"
	"strings"
	"testing"

	"eql/pkg/dialect"
)

const batchTestDDL = `CREATE TABLE child(id BIGINT PRIMARY KEY, owner_id BIGINT, org TEXT, score INT);`

func batchExample() BatchRequest {
	return BatchRequest{
		Dialect: dialect.Postgres, DDL: batchTestDDL, MaxBound: 2,
		QPerItem:       "SELECT id FROM child WHERE owner_id = $1",
		QBatch:         "SELECT owner_id, id FROM child WHERE owner_id = ANY($1::bigint[])",
		BatchKeyColumn: "owner_id", BatchParam: "$1",
	}
}

func checkBatchVerdict(t *testing.T, req BatchRequest, want Verdict) Result {
	t.Helper()
	skipIfNoZ3(t)
	result := CheckBatch(context.Background(), req)
	if result.Verdict != want {
		t.Fatalf("got %s, want %s: %s (issues=%+v, ce=%+v)", result.Verdict, want, result.Summary, result.BlockingIssues, result.Counterexample)
	}
	return result
}

func TestBatchCompositeAndNullable(t *testing.T) {
	r := batchExample()
	r.BatchKeyColumn = ""
	r.ParentKeys = []BatchParentKey{
		{Column: "company", Param: "sqlc.arg(company)", Type: "TEXT", BatchKeyColumn: "org"},
		{Column: "uid", Param: ":owner", Nullable: true, BatchKeyColumn: "owner_id"},
	}
	r.QPerItem = "SELECT id FROM child WHERE org = sqlc.arg('company') AND owner_id = sqlc.narg(owner)"
	r.QBatch = "SELECT org, id, owner_id FROM child WHERE (org, owner_id) IN ($1)"
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.QPerItem = "SELECT id FROM child WHERE org = :company AND owner_id IS NOT DISTINCT FROM :owner"
	checkBatchVerdict(t, r, VerdictNotEquivalent)
	r.BatchParam = ""
	r.QBatch = "SELECT org, id, owner_id FROM child"
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.ParentKeys[0].BatchParam = ":companies"
	r.ParentKeys[1].BatchParam = ":owners"
	r.QBatch += " WHERE org IN (:companies) AND owner_id IN (:owners)"
	r.QPerItem = "SELECT id FROM child WHERE org = :company AND owner_id = :owner"
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
}

func TestBatchParentQueryAttributes(t *testing.T) {
	r := batchExample()
	r.DDL += "CREATE TABLE users(id BIGINT PRIMARY KEY, min_score INT);"
	r.ParentQuery = "SELECT id, min_score FROM users WHERE min_score = 5"
	r.ParentKeyColumn = "id"
	r.ParentAttributes = []BatchParentAttribute{{Column: "min_score", Param: "$2"}}
	r.QPerItem += " AND score > $2"
	r.QBatch += " AND score > 5"
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.QPerItem = "WITH filtered AS (" + r.QPerItem + ") SELECT id FROM filtered"
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.ParentQuery = "SELECT id, min_score FROM users"
	checkBatchVerdict(t, r, VerdictNotEquivalent)
	r.ParentQuery = ""
	r.ParentAttributes[0].Type = "INT"
	r.ParentAttributes[0].Nullable = true
	checkBatchVerdict(t, r, VerdictNotEquivalent)
}

func TestBatchOrderedCollections(t *testing.T) {
	r := batchExample()
	r.QPerItem += " ORDER BY score DESC, id"
	checkBatchVerdict(t, r, VerdictInvalidQuery)
	r.QBatch += " ORDER BY owner_id, score DESC, id"
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.QBatch = strings.Replace(r.QBatch, "score DESC", "score ASC", 1)
	checkBatchVerdict(t, r, VerdictNotEquivalent)
	r.ItemMode, r.TopK = BatchModeTopK, 1
	checkBatchVerdict(t, r, VerdictNotEquivalent)
	r.QBatch = strings.Replace(r.QBatch, "score ASC", "score DESC", 1)
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.QBatch += " LIMIT 1"
	checkBatchVerdict(t, r, VerdictNotEquivalent)
}

func TestBatchChunkBoundaryCoverage(t *testing.T) {
	r := batchExample()
	r.ChunkSize, r.MaxBound = 1, 1
	repeated := false
	r.ParentUnique = &repeated
	got := checkBatchVerdict(t, r, VerdictEquivalentBounded)
	if got.RecommendedMinBound != 2 || len(got.Caveats) == 0 {
		t.Fatalf("expected a chunk boundary caveat: %+v", got)
	}
	r.AutoBound = true
	got = checkBatchVerdict(t, r, VerdictNotEquivalent)
	if got.RequestedBound != 1 || !got.AutoBumpedBound || got.EffectiveBound != 2 {
		t.Fatalf("incorrect auto-bound reporting: %+v", got)
	}
}

func TestBatchParentPositionIsIndependent(t *testing.T) {
	r := batchExample()
	r.ParentQuery = "SELECT owner_id FROM child WHERE score > $2"
	r.QPerItem += " AND score > $2"
	r.QBatch += " AND score > $2"
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.ParentQuery = "SELECT id FROM child WHERE score = $2"
	r.ParentKeyColumn = "id"
	r.BatchKeyColumn = "id"
	r.QPerItem = "SELECT score FROM child WHERE id = $1 AND score = $2"
	r.QBatch = "SELECT id, score FROM child WHERE id IN ($1)"
	checkBatchVerdict(t, r, VerdictNotEquivalent)
	r.QPerItem = "SELECT score FROM child WHERE id = @uid AND score = :score"
	r.ParentParam = "uid"
	r.ParentQuery = "SELECT id FROM child WHERE score = :score"
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
}

func TestBatchFirstRowAndMaps(t *testing.T) {
	r := batchExample()
	r.QPerItem += " ORDER BY id DESC"
	r.QBatch += " ORDER BY id DESC"
	r.ItemMode, r.Grouping = BatchModeFirstRow, "first"
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.Grouping = "last"
	checkBatchVerdict(t, r, VerdictNotEquivalent)
	r.QBatch = strings.Replace(r.QBatch, "id DESC", "id ASC", 1)
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.Grouping = "key_by"
	checkBatchVerdict(t, r, VerdictNotEquivalent)
	r.QBatch = `SELECT owner_id, id FROM (
		SELECT owner_id, id, ROW_NUMBER() OVER (PARTITION BY owner_id ORDER BY id DESC) AS rn
		FROM child WHERE owner_id IN ($1)
	) r WHERE rn = 1`
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.QPerItem = "SELECT id FROM child WHERE owner_id = $1 LIMIT 1"
	checkBatchVerdict(t, r, VerdictInvalidQuery)
}

func TestBatchMissingAndNull(t *testing.T) {
	r := batchExample()
	r.QPerItem = "SELECT SUM(score) FROM child WHERE owner_id = $1"
	r.QBatch = "SELECT owner_id, SUM(score) AS total FROM child WHERE owner_id IN ($1) GROUP BY owner_id"
	r.ItemMode = BatchModeScalarValue
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.MissingKeyDefault = "0"
	checkBatchVerdict(t, r, VerdictNotEquivalent)
	r.QPerItem = "SELECT CASE WHEN COUNT(*) = 0 THEN 0 ELSE SUM(score) END FROM child WHERE owner_id = $1"
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.MissingKeyDefault = "EMPTY_SET"
	checkBatchVerdict(t, r, VerdictNotEquivalent)
	r.ItemMode = BatchModeFirstRow
	r.QPerItem = "SELECT score FROM child WHERE id = $1"
	r.QBatch = "SELECT id, score FROM child WHERE id IN ($1) AND score IS NOT NULL"
	r.BatchKeyColumn = "id"
	checkBatchVerdict(t, r, VerdictNotEquivalent)
}

func TestBatchRepeatedAndChunked(t *testing.T) {
	r := batchExample()
	repeated := false
	r.ParentUnique = &repeated
	r.ItemMode = BatchModeScalarValue
	r.QPerItem = "SELECT COUNT(*) FROM child WHERE owner_id = $1"
	r.QBatch = "SELECT owner_id, COUNT(*) AS cnt FROM child WHERE owner_id IN ($1) GROUP BY owner_id"
	r.MissingKeyDefault = "0"
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.ChunkSize = 1
	checkBatchVerdict(t, r, VerdictNotEquivalent)
	r.ParentUnique = nil
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r = batchExample()
	r.ChunkSize = 1
	r.QPerItem += " ORDER BY id LIMIT 1"
	r.QBatch += " ORDER BY id LIMIT 1"
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.ChunkSize = 2
	checkBatchVerdict(t, r, VerdictNotEquivalent)
}

func TestBatchMySQLPosition(t *testing.T) {
	r := batchExample()
	r.Dialect = dialect.MySQL
	r.ParentParam = "?2"
	r.BatchParam = "?2"
	r.QPerItem = "SELECT id FROM child WHERE score > ? AND owner_id = ?"
	r.QBatch = "SELECT owner_id, id FROM child WHERE score > ? AND owner_id IN (?)"
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.ChunkSize = 1
	checkBatchVerdict(t, r, VerdictEquivalentBounded)
	r.QBatch = "SELECT owner_id, id FROM child WHERE owner_id IN (sqlc.slice('uids')) AND score < ?"
	r.BatchParam = "uids"
	checkBatchVerdict(t, r, VerdictNotEquivalent)
}

func TestBatchBindingLexicalBoundaries(t *testing.T) {
	sql := `SELECT '$1', "$1", $tag$$1$tag$, id$1, $10, $1::int, :uid, sqlc.narg('uid') /* $1 */ FROM child -- $1
		WHERE id = $1; -- trailing comment`
	got, err := bindBatchSQL(dialect.Postgres, sql, map[string]string{"$1": "K", ":uid": "U"}, false)
	if err != nil || got != `SELECT '$1', "$1", $tag$$1$tag$, id$1, $10, K::int, U, U /* $1 */ FROM child -- $1
		WHERE id = K` {
		t.Fatalf("got %q: %v", got, err)
	}
	sql = `SELECT 'IN ($1)', $$= ANY($1)$$, id FROM child /* IN ($1) */ WHERE id = ANY( /*x*/ $1 :: bigint [] )`
	got, err = bindBatchSQL(dialect.Postgres, sql, map[string]string{"$1": "id"}, true)
	if err != nil || strings.Count(got, "FROM _eql_keys") != 1 || !strings.Contains(got, `$$= ANY($1)$$`) {
		t.Fatalf("got %q: %v", got, err)
	}
	sql = "SELECT '?', 'a\\'?', `?`, ? FROM child # ?\n WHERE owner_id = ? AND score > ?"
	got, err = bindBatchSQL(dialect.MySQL, sql, map[string]string{"?2": "K"}, false)
	if err != nil || !strings.HasSuffix(got, "WHERE owner_id = K AND score > :_eql_pos2") {
		t.Fatalf("got %q: %v", got, err)
	}
}

func TestBatchInvalidBindingsAndInconclusiveUniqueness(t *testing.T) {
	for _, param := range []string{"$10", "sqlc.slice('wrong')", "id; SELECT 1"} {
		r := batchExample()
		r.BatchParam = param
		if got := CheckBatch(context.Background(), r); got.Verdict != VerdictInvalidQuery || len(got.BlockingIssues) == 0 {
			t.Fatalf("expected invalid binding %q: %+v", param, got)
		}
	}
	r := batchExample()
	r.Z3Binary = "/nonexistent/eql/z3"
	r.ItemMode = BatchModeFirstRow
	if got := CheckBatch(context.Background(), r); got.Verdict != VerdictUnknown || !strings.Contains(got.Summary, "uniqueness") {
		t.Fatalf("expected blocked uniqueness check: %+v", got)
	}
}
