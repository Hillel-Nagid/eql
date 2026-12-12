package smt_test

import (
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/smt"
)

func TestJSONTable(t *testing.T) {
	for _, tc := range []struct{ q1, q2 string }{
		{`SELECT * FROM JSON_TABLE('[1,null,1]', '$[*]' COLUMNS(i FOR ORDINALITY, v INT PATH '$')) AS j`,
			`SELECT 1,1 UNION ALL SELECT 2,NULL UNION ALL SELECT 3,1`},
		{`SELECT j.id, j.name FROM JSON_TABLE('[{"id":2,"name":"JSON_TABLE (test)"},{"id":3}]', '$[*]' COLUMNS(id INT PATH '$.id', name VARCHAR(20) PATH '$.name')) j`,
			`SELECT 2,'JSON_TABLE (test)' UNION ALL SELECT 3,NULL`},
		{`SELECT count(*) FROM JSON_TABLE('[]', '$[*]' COLUMNS(id INT PATH '$')) j`, `SELECT 0`},
		{`SELECT ?, v, i, ? FROM JSON_TABLE(CAST(? AS JSON), '$[*]' COLUMNS(i FOR ORDINALITY,v BIGINT PATH '$')) j`,
			`SELECT ?, id, n, ? FROM JSON_TABLE(?, '$[*]' COLUMNS(id BIGINT PATH '$', n FOR ORDINALITY)) k`},
		{`SELECT t.id FROM t WHERE id IN (SELECT v FROM JSON_TABLE(sqlc.arg(ids), '$[*]' COLUMNS(v INT PATH '$')) j)`,
			`SELECT id FROM t WHERE id IN (sqlc.slice('ids'))`},
		{`SELECT j.id, k.id FROM JSON_TABLE('[3]', '$[*]' COLUMNS(id INT PATH '$')) j CROSS JOIN JSON_TABLE('[4]', '$[*]' COLUMNS(id INT PATH '$')) k`,
			`SELECT 3,4`},
	} {
		t.Run(tc.q1, func(t *testing.T) {
			got := runVerify(t, dialect.MySQL, collectionDDL, tc.q1, tc.q2, 3)
			if got.Status != smt.StatusUnsat {
				t.Fatalf("expected equivalent: %+v (%+v)", got, got.Counterexample)
			}
		})
	}
}
