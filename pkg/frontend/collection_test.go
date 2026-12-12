package frontend

import (
	"testing"

	"eql/pkg/dialect"
)

func TestCollectionExclusions(t *testing.T) {
	for d, queries := range map[dialect.Dialect][]string{
		dialect.Postgres: {
			`SELECT * FROM unnest($1)`,
			`SELECT * FROM unnest($1::int[][])`,
			`SELECT * FROM unnest(ARRAY[[1],[2]])`,
			`SELECT * FROM unnest(ARRAY[1,'x'])`,
			`SELECT * FROM unnest(ARRAY[1]) AS u(a,b)`,
			`SELECT * FROM unnest($1::int[], $1::text[])`,
			`SELECT * FROM unnest($1::int[]) u(x) WHERE x = ANY($1::text[])`,
			`SELECT * FROM generate_series(1,2)`,
			`SELECT * FROM other.unnest(ARRAY[1])`,
			`SELECT array_agg(id) FROM users`,
			`SELECT array_agg(DISTINCT id ORDER BY id) FROM users`,
			`SELECT json_agg(id ORDER BY name) FROM users`,
			`SELECT json_agg(id ORDER BY id)::text FROM users`,
			`SELECT array_agg(id ORDER BY id) FROM users ORDER BY 1`,
			`SELECT array_agg($1::int[] ORDER BY id) FROM users`,
			`SELECT json_arrayagg(id ORDER BY id ABSENT ON NULL) FROM users`,
		},
		dialect.MySQL: {
			`SELECT * FROM JSON_TABLE(users.id, '$[*]' COLUMNS(i INT PATH '$')) j`,
			`SELECT * FROM JSON_TABLE('[1]', '$' COLUMNS(i INT PATH '$')) j`,
			`SELECT * FROM JSON_TABLE('[1]', '$[*]' COLUMNS(i INT PATH '$' ERROR ON EMPTY)) j`,
			`SELECT * FROM JSON_TABLE('[1]', '$[*]' COLUMNS(i INT PATH '$', i FOR ORDINALITY)) j`,
			`SELECT * FROM JSON_TABLE('[2147483648]', '$[*]' COLUMNS(i INT PATH '$')) j`,
			`SELECT * FROM JSON_TABLE('["text"]', '$[*]' COLUMNS(i VARCHAR(3) PATH '$')) j`,
			`SELECT * FROM JSON_TABLE(?, '$[*]' COLUMNS(i INT PATH '$.id')) j`,
			`SELECT * FROM JSON_TABLE('[]', '$[*]' COLUMNS(NESTED PATH '$' COLUMNS(x INT PATH '$'))) j`,
			`SELECT JSON_ARRAYAGG(id) FROM users`,
			`SELECT JSON_ARRAYAGG(id) OVER () FROM users`,
		},
	} {
		s := testSchema(t, d)
		for _, q := range queries {
			if pa := AnalyzePair(d, q, q, s, AnalyzeOptions{}); len(pa.BlockingIssues()) == 0 {
				t.Errorf("unexpectedly accepted %q", q)
			}
		}
	}
}

func TestCollectionCanonicalOrder(t *testing.T) {
	s := testSchema(t, dialect.Postgres)
	base := `SELECT array_agg(id ORDER BY id) FROM users`
	for _, other := range []string{
		`SELECT array_agg(id ORDER BY id DESC) FROM users`,
		`SELECT array_agg(id ORDER BY id NULLS FIRST) FROM users`,
		`SELECT array_agg(id ORDER BY salary) FROM users`,
		`SELECT array_agg(id ORDER BY id) FILTER (WHERE id > 0) FROM users`,
	} {
		pa := AnalyzePair(dialect.Postgres, base, other, s, AnalyzeOptions{})
		if !pa.CanVerify() || pa.StructurallyIdentical {
			t.Errorf("did not distinguish %s: %+v", other, pa)
		}
	}
}
