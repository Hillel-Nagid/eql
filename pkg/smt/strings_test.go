package smt_test

import (
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/smt"
)

func TestStringOrderAndPrefix(t *testing.T) {
	const ddl = `CREATE TABLE t (id INT PRIMARY KEY, s TEXT COLLATE "C")`
	for _, tc := range []struct {
		left, right string
		want        smt.Status
	}{
		{`'z' COLLATE "C" < 'a'`, `false`, smt.StatusUnsat},
		{`'z' COLLATE "C" < 'a'`, `true`, smt.StatusSat},
		{`s = 'a' AND s < 'Z'`, `false`, smt.StatusUnsat},
		{`s = 'a' AND s > 'Z'`, `s = 'a'`, smt.StatusUnsat},
		{`s LIKE 'ab%'`, `starts_with(s, 'ab')`, smt.StatusUnsat},
		{`s LIKE 'ab%'`, `s >= 'ab' AND s < 'ac'`, smt.StatusUnsat},
		{`s LIKE 'ab%'`, `s ^@ 'a'`, smt.StatusSat},
		{`s LIKE 'ab%' AND s LIKE 'a%'`, `s LIKE 'ab%'`, smt.StatusUnsat},
		{`s LIKE 'a_%'`, `s LIKE 'a%'`, smt.StatusSat},
		{`s LIKE '🐘"%' AND s = '🐘"%'`, `s = '🐘"%'`, smt.StatusUnsat},
		{`s LIKE '%'`, `s IS NOT NULL`, smt.StatusUnsat},
	} {
		t.Run(tc.left+tc.right, func(t *testing.T) {
			got := runVerify(t, dialect.Postgres, ddl,
				`SELECT id FROM t WHERE `+tc.left, `SELECT id FROM t WHERE `+tc.right, 1)
			if got.Status != tc.want {
				t.Fatalf("got %s, want %s: %s", got.Status, tc.want, got.ErrMsg)
			}
		})
	}
}

func TestStringCollationPrecedence(t *testing.T) {
	const ddl = `CREATE TABLE t (id INT PRIMARY KEY, s VARCHAR(16) COLLATE utf8mb4_bin)`
	for _, tc := range []struct {
		left, right string
		want        smt.Status
	}{
		{`s = 'A' COLLATE utf8mb4_0900_ai_ci`, `s = 'a' COLLATE utf8mb4_0900_ai_ci`, smt.StatusUnsat},
		{`s COLLATE utf8mb4_0900_ai_ci < 'A'`, `s COLLATE utf8mb4_0900_ai_ci < 'a'`, smt.StatusUnsat},
		{`s COLLATE utf8mb4_0900_bin < 'A'`, `s COLLATE utf8mb4_0900_bin < 'a'`, smt.StatusSat},
		{`s = 'A'`, `s = 'A '`, smt.StatusUnsat},
		{`s LIKE 'A'`, `s LIKE 'A '`, smt.StatusSat},
	} {
		t.Run(tc.left, func(t *testing.T) {
			got := runVerify(t, dialect.MySQL, ddl,
				`SELECT id FROM t WHERE `+tc.left, `SELECT id FROM t WHERE `+tc.right, 1)
			if got.Status != tc.want {
				t.Fatalf("got %s, want %s: %s", got.Status, tc.want, got.ErrMsg)
			}
		})
	}
}
