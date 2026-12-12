package smt_test

import (
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/smt"
)

const collectionDDL = `CREATE TABLE t (id INT PRIMARY KEY, x INT, g INT);`

func TestUnnest(t *testing.T) {
	for _, tc := range []struct{ q1, q2 string }{
		{`SELECT * FROM unnest(ARRAY[7,NULL,7]) WITH ORDINALITY u(v,i)`,
			`SELECT * FROM (VALUES (7,1),(NULL,2),(7,3)) t(v,i)`},
		{`SELECT u.* FROM unnest(ARRAY[1,2],ARRAY[5]) WITH ORDINALITY AS u`,
			`SELECT * FROM (VALUES (1,5,1),(2,NULL,2)) t(a,b,c)`},
		{`SELECT u FROM t CROSS JOIN unnest(ARRAY[t.id,t.x]) AS u`,
			`SELECT id FROM t UNION ALL SELECT x FROM t`},
		{`SELECT count(*) FROM unnest(ARRAY[]::int[])`, `SELECT cardinality(ARRAY[]::int[])`},
		{`SELECT id FROM t WHERE id = ANY(ARRAY[7, NULL, 3])`,
			`SELECT id FROM t WHERE id IN (SELECT v FROM unnest(ARRAY[7, NULL, 3]) v)`},
		{`SELECT count(*) FROM unnest($1::int[]) WHERE $1::int[] IS NULL`, `SELECT 0`},
		{`SELECT count(*) FROM unnest(NULL::int[])`, `SELECT 0`},
		{`SELECT count(*) FROM unnest($1::bigint[])`,
			`SELECT coalesce(cardinality($1::bigint[]),0)`},
		{`SELECT id FROM t WHERE id = ANY(sqlc.arg(ids)::int[])`,
			`SELECT id FROM t WHERE id IN (SELECT v FROM unnest(sqlc.arg(ids)::int[]) AS u(v))`},
		{`SELECT max(ordinality) FROM unnest(:ids::int[]) WITH ORDINALITY`,
			`SELECT array_length(:ids::int[],1)`},
	} {
		t.Run(tc.q1, func(t *testing.T) {
			got := runVerify(t, dialect.Postgres, collectionDDL, tc.q1, tc.q2, 3)
			if got.Status != smt.StatusUnsat {
				t.Fatalf("expected equivalent: %+v (%+v)", got, got.Counterexample)
			}
		})
	}
	got := runVerify(t, dialect.Postgres, collectionDDL,
		`SELECT count(*) FROM unnest($1::int[])`,
		`SELECT count(v) FROM unnest($1::int[]) u(v)`, 1)
	if got.Status != smt.StatusSat || got.Counterexample.Params["$1"].([]any)[0] != nil {
		t.Fatalf("expected array with a NULL element: %+v", got)
	}
}
