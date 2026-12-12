package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"

	"eql/pkg/checker"
	"eql/pkg/diff"
	"eql/pkg/plan"
	"eql/pkg/smt"
	"eql/pkg/validator"
)

var workflowExamples = map[string]string{
	"check-family":     `{"ddl":"CREATE TABLE t(id int)","q1":"SELECT id FROM t WHERE $1::int IS NULL OR id=$1","variants":[{"name":"all","when":{"param":"$1","op":"is_null"},"sql":"SELECT id FROM t"},{"name":"by_id","when":{"param":"$1","op":"not_null"},"sql":"SELECT id FROM t WHERE id=$1"}]}`,
	"check-pagination": `{"ddl":"CREATE TABLE t(id int PRIMARY KEY)","q_offset":"SELECT id FROM t ORDER BY id","q_keyset":"SELECT id FROM t WHERE id>$1 ORDER BY id","cursor_columns":["id"],"page_size":1,"max_pages":3}`,
	"check-dml":        `{"ddl":"CREATE TABLE t(id int)","q1":"DELETE FROM t WHERE id<0","q2":"DELETE FROM t WHERE 0>id"}`,
	"check-workload":   `{"ddl":"CREATE TABLE t(id int PRIMARY KEY)","q1":"SELECT id FROM t","items":[{"name":"hot","weight":25,"q2":"SELECT id FROM t WHERE id IS NOT NULL"}]}`,
	"diff":             `{"dialect":"postgres","dsn":"...","q1":"SELECT $1::int","q2":"SELECT 1","semantics":"bag","profiles":[{"name":"one","params":{"$1":1}}]}`,
	"replay":           `{"dsn":"...","fixture":<counterexample.fixture from check>}`,
	"explain-diff":     `{"dialect":"postgres","dsn":"...","q1":"SELECT $1::int","q2":"SELECT 1","profiles":[{"name":"one","params":{"$1":{"type":"int","value":1}}}],"analyze":false}`,
}

type replayRequest struct {
	DSN     string            `json:"dsn"`
	Fixture smt.ReplayFixture `json:"fixture"`
}

func verdictCode(v checker.Verdict) int {
	switch v {
	case checker.VerdictEquivalent, checker.VerdictEquivalentBounded:
		return 0
	case checker.VerdictNotEquivalent:
		return 1
	default:
		return 2
	}
}

func runWorkflow(name string, args []string, in io.Reader, out io.Writer) int {
	fs := flag.NewFlagSet(name, flag.ContinueOnError)
	stdin := fs.Bool("stdin", false, "read a JSON object")
	fs.Usage = func() {
		fmt.Fprintf(fs.Output(), "Usage: eql %s --stdin\n%s\n", name, workflowExamples[name])
		if name == "diff" || name == "explain-diff" || name == "replay" {
			fmt.Fprintln(fs.Output(), "EQL_DSN can supply an omitted DSN. Use trusted SELECTs and a read-only user for snapshots. ANALYZE executes the queries. Fixtures require a disposable database.")
		}
	}
	if err := fs.Parse(args); err != nil {
		if err == flag.ErrHelp {
			return 0
		}
		return 2
	}
	if !*stdin || fs.NArg() != 0 {
		fs.Usage()
		return 2
	}
	var req any
	switch name {
	case "check-family":
		req = &checker.FamilyRequest{Request: checker.Request{AutoBound: true, MinimizeCounterexample: true}}
	case "check-workload":
		req = &checker.WorkloadRequest{Request: checker.Request{AutoBound: true}}
	case "check-pagination":
		req = &checker.PaginationRequest{AutoBound: true}
	case "check-dml":
		req = &checker.DMLRequest{}
	case "diff":
		req = &diff.Request{DSN: os.Getenv("EQL_DSN")}
	case "explain-diff":
		req = &plan.Request{DSN: os.Getenv("EQL_DSN")}
	case "replay":
		req = &replayRequest{DSN: os.Getenv("EQL_DSN")}
	default:
		return 2
	}
	enc := json.NewEncoder(out)
	fail := func(err error) int {
		_ = enc.Encode(map[string]string{"error": err.Error(), "status": "inconclusive"})
		return 2
	}
	if err := decodeRequest(in, req); err != nil {
		return fail(err)
	}
	ctx := context.Background()
	var result any
	code := 0
	switch r := req.(type) {
	case *checker.FamilyRequest:
		v := checker.CheckFamily(ctx, *r)
		result, code = v, verdictCode(v.Verdict)
	case *checker.PaginationRequest:
		v := checker.CheckPagination(ctx, *r)
		result, code = v, verdictCode(v.Verdict)
	case *checker.DMLRequest:
		v := checker.CheckDML(ctx, *r)
		result, code = v, verdictCode(v.Verdict)
	case *checker.WorkloadRequest:
		v, err := checker.CheckWorkload(ctx, *r)
		if err != nil {
			return fail(err)
		}
		for _, item := range v.Items {
			code = max(code, verdictCode(item.Result.Verdict))
		}
		result = v
	case *diff.Request:
		v, err := diff.Run(ctx, *r)
		if err != nil {
			return fail(err)
		}
		result = v
		if !v.Equal {
			code = 1
		}
	case *plan.Request:
		v, err := plan.Run(ctx, *r)
		if err != nil {
			return fail(err)
		}
		result = v
		if v.Regressed {
			code = 1
		}
	case *replayRequest:
		if r.DSN == "" {
			return fail(fmt.Errorf("replay requires a disposable database DSN"))
		}
		v, err := checker.Replay(ctx, validator.NewSQLValidator(r.DSN), r.Fixture)
		if err != nil {
			return fail(err)
		}
		result = v
		if v.Inconclusive {
			code = 2
		} else if v.Confirmed {
			code = 1
		}
	}
	if err := enc.Encode(result); err != nil {
		return 2
	}
	return code
}
