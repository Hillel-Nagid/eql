package smt_test

import (
	"testing"

	"eql/pkg/dialect"
	"eql/pkg/smt"
)

func TestPostgresJSONSemantics(t *testing.T) {
	const ddl = `CREATE TABLE events(id INT PRIMARY KEY, title TEXT, payload JSONB NOT NULL)`
	for _, tc := range []struct {
		left, right string
		want        smt.Status
	}{
		{`payload->>'kind' IS NULL`, `payload IS NULL`, smt.StatusSat},
		{`payload->'kind' IS NULL`, `payload->>'kind' IS NULL`, smt.StatusSat},
		{`payload->'kind' IS NOT NULL`, `payload ? 'kind'`, smt.StatusSat},
		{`payload->'kind' IS NOT NULL AND NOT (payload ? 'kind')`, `false`, smt.StatusUnsat},
		{`payload->>'kind' IS NULL`, `payload->'kind' IS NULL OR payload->'kind' = 'null'::jsonb`, smt.StatusUnsat},
		{`payload->'obj'->>'kind'`, `payload #>> '{obj,kind}'`, smt.StatusUnsat},
		{`payload->'obj'->>'kind'`, `payload #>> ARRAY['obj','kind']`, smt.StatusUnsat},
		{`payload->'obj'->>'kind'`, `jsonb_extract_path_text(payload, 'obj', 'kind')`, smt.StatusUnsat},
		{`payload->'obj'->>'kind'`, `payload->>'obj.kind'`, smt.StatusSat},
		{`jsonb_build_object('k', title)->>'k'`, `title`, smt.StatusUnsat},
		{`jsonb_build_object('k', title)->'k' IS NULL`, `false`, smt.StatusUnsat},
		{`jsonb_build_object('k', title)->'missing' IS NULL`, `true`, smt.StatusUnsat},
		{`jsonb_build_object('k', NULL) ? 'k'`, `true`, smt.StatusUnsat},
		{`jsonb_build_object('k', NULL)->'k'`, `'null'::jsonb`, smt.StatusUnsat},
		{`jsonb_build_object('k', 1, 'k', 2)->>'k'`, `'2'`, smt.StatusUnsat},
		{`'{"a":[1,"two",null]}'::jsonb #>> '{a,1}'`, `'two'`, smt.StatusUnsat},
		{`'{"a":[1,"two",null]}'::jsonb #>> '{a,2}' IS NULL`, `true`, smt.StatusUnsat},
		{`'{"a":[1,"two",null]}'::jsonb #> '{a,2}' IS NULL`, `false`, smt.StatusUnsat},
		{`'{"a":[1,"two",null]}'::jsonb #> '{a,3}' IS NULL`, `true`, smt.StatusUnsat},
		{`jsonb_build_array(title, id)->>-2`, `title`, smt.StatusUnsat},
		{`to_jsonb(t) - 'payload'`, `jsonb_build_object('title', title, 'id', id)`, smt.StatusUnsat},
		{`to_jsonb(t) - 'payload'`, `jsonb_build_object('id', id)`, smt.StatusSat},
		{`(to_jsonb(t) - 'payload')->>'payload' IS NULL`, `true`, smt.StatusUnsat},
	} {
		t.Run(tc.left+tc.right, func(t *testing.T) {
			res := runVerify(t, dialect.Postgres, ddl,
				`SELECT `+tc.left+` FROM events t`, `SELECT `+tc.right+` FROM events t`, 1)
			if res.Status != tc.want {
				t.Fatalf("got %s, want %s: %s", res.Status, tc.want, res.ErrMsg)
			}
		})
	}
}

func TestMySQLJSONSemantics(t *testing.T) {
	const ddl = `CREATE TABLE t (s TEXT, j JSON NOT NULL)`
	for _, tc := range []struct {
		left, right string
		want        smt.Status
	}{
		{`JSON_EXTRACT(j, '$.k') IS NULL`, `j IS NULL`, smt.StatusSat},
		{`JSON_EXTRACT(j, '$.a.b')`, `JSON_EXTRACT(JSON_EXTRACT(j,'$.a'),'$.b')`, smt.StatusUnsat},
		{`JSON_EXTRACT(JSON_OBJECT('k',s),'$.k') IS NULL`, `false`, smt.StatusUnsat},
		{`JSON_EXTRACT(JSON_OBJECT('k',s),'$.missing') IS NULL`, `true`, smt.StatusUnsat},
		{`JSON_UNQUOTE(JSON_EXTRACT(JSON_OBJECT('k',NULL),'$.k'))`, `'null'`, smt.StatusUnsat},
	} {
		t.Run(tc.left, func(t *testing.T) {
			res := runVerify(t, dialect.MySQL, ddl,
				`SELECT `+tc.left+` FROM t`, `SELECT `+tc.right+` FROM t`, 1)
			if res.Status != tc.want {
				t.Fatalf("got %s, want %s: %s", res.Status, tc.want, res.ErrMsg)
			}
		})
	}
}
