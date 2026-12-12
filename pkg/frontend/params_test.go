package frontend

import (
	"testing"

	"eql/pkg/dialect"
)

func TestNullabilityComesFromSource(t *testing.T) {
	for _, d := range []dialect.Dialect{dialect.Postgres, dialect.MySQL} {
		s := testSchema(t, d)
		for _, sql := range []string{
			"SELECT sqlc.narg(x), sqlc.arg(x)",
			"SELECT sqlc.arg(x), sqlc.narg(x)",
		} {
			_, meta := PreprocessParams(d, sql)
			for _, m := range meta {
				if !m.Nullable {
					t.Fatalf("%s: narg lost in %q: %+v", d, sql, meta)
				}
			}
		}
		pa := AnalyzePair(d, "SELECT sqlc.narg(x), sqlc.arg(y)", "SELECT sqlc.arg(x), sqlc.narg(y)", s, AnalyzeOptions{})
		if !pa.CanVerify() {
			t.Fatalf("%s: %+v", d, pa.Issues)
		}
		for _, query := range []*SingleAnalysis{pa.Q1, pa.Q2} {
			params := InferParams(query.IR)
			if !params["x"].Nullable || params["y"].Nullable {
				t.Fatalf("%s %s: expected nullable x and non-null y", d, query.QueryID)
			}
		}
	}
}
