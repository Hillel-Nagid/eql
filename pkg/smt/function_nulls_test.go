package smt_test

import (
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/smt"
)

func TestFunctionNullability(t *testing.T) {
	for _, tc := range []struct {
		dialect       dialect.Dialect
		first, second string
		want          smt.Status
	}{
		{dialect.Postgres, `greatest(n,0)`, `CASE WHEN n>0 THEN n ELSE 0 END`, smt.StatusUnsat},
		{dialect.Postgres, `least(n,5)`, `CASE WHEN n<5 THEN n ELSE 5 END`, smt.StatusUnsat},
		{dialect.MySQL, `greatest(n,0)`, `IF(n<0,0,n)`, smt.StatusUnsat},
		{dialect.MySQL, `least(n,5)`, `CASE WHEN n<5 THEN n ELSE 5 END`, smt.StatusSat},
		{dialect.Postgres, `greatest(a,b) IS NULL`, `a IS NULL AND b IS NULL`, smt.StatusUnsat},
		{dialect.Postgres, `least(a,b) IS NULL`, `false`, smt.StatusSat},
		{dialect.MySQL, `least(a,b) IS NULL`, `a IS NULL OR b IS NULL`, smt.StatusUnsat},
		{dialect.Postgres, `concat_ws(a,b) IS NULL`, `a IS NULL`, smt.StatusUnsat},
		{dialect.MySQL, `concat_ws(a,b) IS NULL`, `a IS NULL`, smt.StatusUnsat},
		{dialect.Postgres, `regexp_substr(a,'x') IS NULL`, `a IS NULL`, smt.StatusSat},
		{dialect.MySQL, `sqrt(n) IS NULL`, `n IS NULL`, smt.StatusSat},
		{dialect.Postgres, `concat(1)`, `concat('x')`, smt.StatusSat},
		{dialect.Postgres, `jsonb_build_object('a', a) IS NULL`, `false`, smt.StatusUnsat},
		{dialect.MySQL, `json_array(a) IS NULL`, `false`, smt.StatusUnsat},
	} {
		t.Run(string(tc.dialect)+tc.first, func(t *testing.T) {
			res := runVerify(t, tc.dialect, `CREATE TABLE t(a TEXT, b TEXT, n INT)`,
				`SELECT `+tc.first+` FROM t`, `SELECT `+tc.second+` FROM t`, 1)
			if res.Status != tc.want {
				t.Fatalf("got %s, want %s: %s", res.Status, tc.want, res.ErrMsg)
			}
		})
	}
}
