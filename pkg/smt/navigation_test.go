package smt_test

import (
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/smt"
)

func TestNavigationWindows(t *testing.T) {
	const ddl = `CREATE TABLE t (id INT PRIMARY KEY, g INT, v INT)`
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		for _, tc := range []struct {
			a, b string
			same bool
		}{
			{`LAG(v, 0, 42) OVER (ORDER BY id)`, `v`, true},
			{`LEAD(v, 3, id) OVER (ORDER BY id)`, `id`, true},
			{`LAG(v) OVER (PARTITION BY g ORDER BY id ROWS CURRENT ROW)`, `FIRST_VALUE(v) OVER (PARTITION BY g ORDER BY id ROWS BETWEEN 1 PRECEDING AND 1 PRECEDING)`, true},
			{`LEAD(v) OVER (PARTITION BY g ORDER BY id DESC)`, `LAST_VALUE(v) OVER (PARTITION BY g ORDER BY id DESC ROWS BETWEEN 1 FOLLOWING AND 1 FOLLOWING)`, true},
			{`LAST_VALUE(id) OVER (PARTITION BY g ORDER BY id ROWS BETWEEN CURRENT ROW AND UNBOUNDED FOLLOWING)`, `MAX(id) OVER (PARTITION BY g)`, true},
			{`LAST_VALUE(id) OVER (ORDER BY g)`, `id`, false},
			{`LAG(v, 1, 7) OVER (ORDER BY id)`, `COALESCE(LAG(v) OVER (ORDER BY id), 7)`, false},
		} {
			res := runVerify(t, d, ddl, `SELECT id, `+tc.a+` FROM t`, `SELECT id, `+tc.b+` FROM t`, 2)
			want := smt.StatusSat
			if tc.same {
				want = smt.StatusUnsat
			}
			if res.Status != want {
				t.Errorf("%s: %s vs %s: expected %s, got %s: %s", d, tc.a, tc.b, want, res.Status, res.ErrMsg)
			}
		}
	}
}
