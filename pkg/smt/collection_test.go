package smt_test

import (
	"reflect"
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/smt"
)

func TestOrderedCollections(t *testing.T) {
	for _, tc := range []struct {
		dialect dialect.Dialect
		q1, q2  string
		want    smt.Status
	}{
		{dialect.Postgres, `SELECT array_agg(x ORDER BY id) FROM t`,
			`SELECT array_agg(x ORDER BY -id DESC) FROM t`, smt.StatusUnsat},
		{dialect.Postgres, `SELECT g, jsonb_agg(x ORDER BY id DESC) FROM t GROUP BY g`,
			`SELECT g, jsonb_agg(x ORDER BY id) FROM t GROUP BY g`, smt.StatusSat},
		{dialect.Postgres, `SELECT array_agg(id ORDER BY x,id) FROM t`,
			`SELECT array_agg(id ORDER BY x NULLS FIRST,id) FROM t`, smt.StatusSat},
		{dialect.Postgres, `SELECT json_agg(x ORDER BY id) FILTER (WHERE x > $1) FROM t`,
			`SELECT json_agg(x ORDER BY id) FROM t WHERE x > $1`, smt.StatusUnsat},
		{dialect.Postgres, `SELECT json_arrayagg(x ORDER BY id NULL ON NULL) FROM t`,
			`SELECT json_agg(x ORDER BY id) FROM t`, smt.StatusUnsat},
		{dialect.Postgres, `SELECT array_agg(x ORDER BY id) IS NULL FROM t`,
			`SELECT count(*)=0 FROM t`, smt.StatusUnsat},
		{dialect.Postgres, `SELECT array_agg(x ORDER BY id) FROM t`,
			`SELECT array_agg(x ORDER BY id) FROM (SELECT * FROM t UNION ALL SELECT * FROM t WHERE false) s`, smt.StatusUnsat},
		{dialect.Postgres, `SELECT array_agg(id ORDER BY x) FROM t`,
			`SELECT array_agg(id ORDER BY x) FROM t WHERE true`, smt.StatusUnknown},
		{dialect.Postgres, `SELECT array_agg(x) OVER (ORDER BY id) FROM t`,
			`SELECT array_agg(x) OVER (ORDER BY -id DESC) FROM t`, smt.StatusUnsat},
		{dialect.MySQL, `SELECT id, JSON_ARRAYAGG(x) OVER (PARTITION BY g ORDER BY id) FROM t`,
			`SELECT id, JSON_ARRAYAGG(x) OVER (PARTITION BY g ORDER BY id ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW) FROM t`, smt.StatusUnsat},
		{dialect.MySQL, `SELECT id, JSON_ARRAYAGG(x) OVER (ORDER BY id) FROM t`,
			`SELECT id, JSON_ARRAYAGG(x) OVER (ORDER BY id DESC) FROM t`, smt.StatusSat},
	} {
		t.Run(tc.q1, func(t *testing.T) {
			got := runVerify(t, tc.dialect, collectionDDL, tc.q1, tc.q2, 3)
			if got.Status != tc.want {
				t.Fatalf("wanted %s, got %+v (%+v)", tc.want, got, got.Counterexample)
			}
		})
	}
}

func TestCollectionWitness(t *testing.T) {
	got := runVerify(t, dialect.Postgres, collectionDDL,
		`SELECT array_agg(v ORDER BY v NULLS FIRST) FROM unnest(ARRAY[7,7,NULL]) v`,
		`SELECT array_agg(v ORDER BY v) FILTER (WHERE v IS NOT NULL) FROM unnest(ARRAY[7,7,NULL]) v`, 2)
	if got.Status != smt.StatusSat || !reflect.DeepEqual(got.Counterexample.Q1Result.Rows[0][0], []any{nil, int64(7), int64(7)}) ||
		!reflect.DeepEqual(got.Counterexample.Q2Result.Rows[0][0], []any{int64(7), int64(7)}) {
		t.Fatalf("expected sorted collections with duplicates and nulls, got %+v (%+v)", got, got.Counterexample)
	}
}
