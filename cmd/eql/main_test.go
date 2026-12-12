package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"strings"
	"testing"

	"eql/pkg/checker"
)

func TestWorkflowExamples(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil {
		t.Skip("z3 unavailable")
	}
	for name, example := range workflowExamples {
		if !strings.HasPrefix(name, "check-") {
			continue
		}
		t.Run(name, func(t *testing.T) {
			var out bytes.Buffer
			if code := runWorkflow(name, []string{"--stdin"}, strings.NewReader(example), &out); code != 0 || !json.Valid(out.Bytes()) {
				t.Fatalf("exit %d: %s", code, out.String())
			}
		})
	}
}

func TestJSONRequestOptions(t *testing.T) {
	var req checker.Request
	req.AutoBound = true
	req.StrictOrderBy = true
	if err := decodeRequest(strings.NewReader(`{"auto_bound":false}`), &req); err != nil || req.AutoBound || !req.StrictOrderBy {
		t.Fatalf("defaults: %v %+v", err, req)
	}
	for _, bad := range []string{`null`, `{} {}`, `{"strict_order":true}`} {
		if decodeRequest(strings.NewReader(bad), &req) == nil {
			t.Errorf("invalid request accepted: %s", bad)
		}
	}
}

func TestCLIStdinParity(t *testing.T) {
	if os.Getenv("EQL_TEST_CLI") == "1" {
		os.Exit(runCheck([]string{"--stdin", "--strict-order"}, false))
	}
	for _, tc := range []struct {
		original, candidate string
		verdict             checker.Verdict
	}{
		{"SELECT id FROM t ORDER BY id LIMIT 5", "SELECT id FROM t ORDER BY id LIMIT 6", checker.VerdictNotEquivalent},
		{"SELECT id FROM t ORDER BY id", "SELECT id FROM t", checker.VerdictInvalidQuery},
	} {
		cmd := exec.Command(os.Args[0], "-test.run=^TestCLIStdinParity$")
		cmd.Env = append(os.Environ(), "EQL_TEST_CLI=1")
		b, _ := json.Marshal(map[string]string{"q1": tc.original, "q2": tc.candidate, "ddl": "CREATE TABLE t(id INT PRIMARY KEY)"})
		cmd.Stdin = strings.NewReader(string(b))
		out, _ := cmd.Output()
		var result checker.Result
		if err := json.Unmarshal(out, &result); err != nil || result.Verdict != tc.verdict {
			t.Fatalf("%s: %s (%v)", tc.candidate, out, err)
		}
	}
}
