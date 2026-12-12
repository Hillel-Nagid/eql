package schema

import (
	"fmt"
	"strings"

	pg_query "github.com/pganalyze/pg_query_go/v18"
)

// pg_dump emits psql commands which are not part of PostgreSQL's SQL
// grammar. Parse SQL up to each COPY header before skipping its data: data
// can contain arbitrary SQL, and COPY-looking text may be in a routine.
func parsePGDump(ddl string) (*pg_query.ParseResult, error) {
	if !strings.Contains(ddl, `\`) {
		return pg_query.Parse(ddl, pg_query.ParseDefault)
	}
	var out pg_query.ParseResult
	var sql strings.Builder
	inCopy := false
	for line := range strings.Lines(ddl) {
		text := strings.TrimSpace(line)
		if inCopy {
			if strings.TrimRight(line, "\r\n") == `\.` {
				inCopy = false
			}
			continue
		}
		if strings.HasPrefix(text, `\restrict `) || strings.HasPrefix(text, `\unrestrict `) {
			continue
		}
		sql.WriteString(line)
		if len(text) < 5 || !strings.EqualFold(text[:5], "COPY ") || !strings.HasSuffix(text, ";") {
			continue
		}
		chunk, err := pg_query.Parse(sql.String(), pg_query.ParseDefault)
		if err != nil || len(chunk.Stmts) == 0 {
			continue
		}
		last := len(chunk.Stmts) - 1
		cp := chunk.Stmts[last].GetStmt().GetCopyStmt()
		if cp.GetIsFrom() && cp.GetFilename() == "" && !cp.GetIsProgram() {
			out.Stmts = append(out.Stmts, chunk.Stmts[:last]...)
			inCopy = true
			sql.Reset()
		}
	}
	if inCopy {
		return nil, fmt.Errorf("unterminated COPY FROM stdin data")
	}
	chunk, err := pg_query.Parse(sql.String(), pg_query.ParseDefault)
	if err != nil {
		return nil, err
	}
	out.Stmts = append(out.Stmts, chunk.Stmts...)
	return &out, nil
}

// mysqldump uses DELIMITER blocks for stored routines and triggers, not
// table definitions. Do not interpret SQL inside a routine as migrations.
func stripMySQLRoutines(ddl string) (string, bool, error) {
	var sql strings.Builder
	var skipping, skipped bool
	for line := range strings.Lines(ddl) {
		text := strings.TrimSpace(line)
		if len(text) > 9 && strings.EqualFold(text[:9], "DELIMITER") && (text[9] == ' ' || text[9] == '\t') {
			skipping = strings.TrimSpace(text[9:]) != ";"
			skipped = true
			continue
		}
		if !skipping {
			sql.WriteString(line)
		}
	}
	if skipping {
		return "", false, fmt.Errorf("unterminated MySQL DELIMITER block")
	}
	return sql.String(), skipped, nil
}
