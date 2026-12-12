package checker

import "testing"

func TestIncrementalWorkload(t *testing.T) {
	skipIfNoZ3(t)
	req := WorkloadRequest{Request: Request{DDL: `CREATE TABLE t(id int PRIMARY KEY, v int)`, Q1: `SELECT id FROM t`, MaxBound: 2},
		Items: []WorkloadItem{
			{Name: "identity", Q2: `SELECT id FROM t WHERE id IS NOT NULL`, Weight: 10},
			{Name: "missing", Q2: `SELECT id FROM t WHERE v>1`},
			{Name: "join", Q2: `SELECT a.id FROM t a JOIN t b ON a.id=b.id`},
			{Name: "extra", Q2: `SELECT id FROM t UNION ALL SELECT 4`},
			{Name: "repeat", Q2: `SELECT id FROM t WHERE id IS NOT NULL`, Weight: 4},
		}}
	got, err := CheckWorkload(t.Context(), req)
	if err != nil {
		t.Fatal(err)
	}
	for i, item := range got.Items {
		check := req.Request
		check.Q2 = req.Items[i].Q2
		fresh := Check(t.Context(), check)
		if item.Result.Verdict != fresh.Verdict || item.Result.VerifiedBound != fresh.VerifiedBound {
			t.Fatalf("%s: incremental %+v vs fresh %+v", item.Name, item.Result, fresh)
		}
	}
	if got.Weight != 17 || got.ByVerdict[VerdictNotEquivalent] != 2 || got.Items[4].ReusedFrom != "identity" {
		t.Fatal(got)
	}
}
