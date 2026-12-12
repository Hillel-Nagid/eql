package validator

import (
	"context"
	"database/sql"
	"encoding/base64"
	"encoding/json"
	"errors"
	"fmt"
	"slices"
	"strconv"
	"strings"
	"time"
	"unicode/utf8"

	"github.com/go-sql-driver/mysql"
	"github.com/jackc/pgx/v5/pgconn"
)

// Cell is a lossless, JSON-safe SQL value. Value is textual even for numeric
// columns, so JSON consumers need not round to the nearest IEEE-754 double.
type Cell struct {
	Type     string `json:"type"`
	Null     bool   `json:"null,omitempty"`
	Value    string `json:"value"`
	Encoding string `json:"encoding,omitempty"`
}

func cell(typ string, value any) (Cell, error) {
	c := Cell{Type: typ}
	switch v := value.(type) {
	case nil:
		c.Null = true
	case []byte:
		switch typ {
		case "BYTEA", "BINARY", "VARBINARY", "BIT", "TINYBLOB", "BLOB", "MEDIUMBLOB", "LONGBLOB", "GEOMETRY", "[]uint8":
			c.Encoding = "base64"
			c.Value = base64.StdEncoding.EncodeToString(v)
		default:
			c.Value = string(v)
		}
	case string:
		c.Value = v
	case time.Time:
		c.Value = v.Format(time.RFC3339Nano)
	case int, int32, int64, uint, uint64, bool, json.Number:
		c.Value = fmt.Sprint(v)
	case float32:
		c.Value = strconv.FormatFloat(float64(v), 'g', -1, 32)
	case float64:
		c.Value = strconv.FormatFloat(v, 'g', -1, 64)
	case Cell:
		return v, nil
	default:
		return Cell{}, fmt.Errorf("unsupported result type %T", v)
	}
	if !utf8.ValidString(c.Value) {
		c.Encoding = "base64"
		c.Value = base64.StdEncoding.EncodeToString([]byte(c.Value))
	}
	return c, nil
}

type ResultSet struct {
	Types []string
	Rows  [][]Cell
	Err   error
}

func (s ResultSet) values() [][]any {
	rows := make([][]any, len(s.Rows))
	for i, r := range s.Rows {
		rows[i] = make([]any, len(r))
		for j := range r {
			rows[i][j] = r[j]
		}
	}
	return rows
}

// QueryPair runs both statements even after a semantic error in the first.
// Setup, binding, transport, scan and budget failures abort the comparison;
// only known SQL runtime failures may be compared as query outcomes.
func QueryPair(ctx context.Context, tx *sql.Tx, pair [2]BoundQuery, maxRows, maxBytes int) ([2]ResultSet, error) {
	var results [2]ResultSet
	checked := make(map[mysqlTable]bool)
	for i, q := range pair {
		// A repeatable-read transaction cannot give a snapshot of a
		// nontransactional MySQL table. Unknown view sources are unsafe too.
		for _, t := range q.mysqlTables {
			if checked[t] {
				continue
			}
			var engine sql.NullString
			err := tx.QueryRowContext(ctx, `SELECT ENGINE FROM information_schema.tables WHERE table_schema=COALESCE(NULLIF(?, ''), DATABASE()) AND table_name=?`, t.schema, t.name).Scan(&engine)
			if err == sql.ErrNoRows && t.mayBeCTE {
				continue
			}
			if err != nil {
				return results, fmt.Errorf("cannot verify snapshot for %s: %w", t.name, err)
			}
			if !strings.EqualFold(engine.String, "InnoDB") {
				return results, fmt.Errorf("snapshot requires an InnoDB table: %s", t.name)
			}
			checked[t] = true
		}
		if _, err := tx.ExecContext(ctx, "SAVEPOINT eql_query"); err != nil {
			return results, fmt.Errorf("savepoint: %w", err)
		}
		r, err := query(ctx, tx, q, maxRows, maxBytes)
		if err != nil {
			if !runtimeError(err) {
				return results, fmt.Errorf("q%d: %w", i+1, err)
			}
			r = ResultSet{Err: err}
		}
		if _, err := tx.ExecContext(ctx, "ROLLBACK TO SAVEPOINT eql_query"); err != nil {
			return results, fmt.Errorf("rollback savepoint: %w", err)
		}
		if _, err := tx.ExecContext(ctx, "RELEASE SAVEPOINT eql_query"); err != nil {
			return results, fmt.Errorf("release savepoint: %w", err)
		}
		results[i] = r
	}
	return results, ctx.Err()
}

func runtimeError(err error) bool {
	var pg *pgconn.PgError
	if errors.As(err, &pg) {
		if strings.Contains(strings.ToLower(pg.Where), "parameter $") {
			return false
		}
		switch pg.Code {
		case "21000", "22003", "22012":
			return true
		}
	}
	var my *mysql.MySQLError
	if errors.As(err, &my) {
		switch my.Number {
		case 1242, 1365, 1690:
			return true
		}
	}
	return false
}

func query(ctx context.Context, tx *sql.Tx, q BoundQuery, maxRows, maxBytes int) (ResultSet, error) {
	var set ResultSet
	rows, err := tx.QueryContext(ctx, q.SQL, q.Args...)
	if err != nil {
		return set, err
	}
	defer rows.Close()
	cols, err := rows.ColumnTypes()
	if err != nil {
		return set, err
	}
	raw := make([]any, len(cols))
	ptrs := make([]any, len(cols))
	for i, col := range cols {
		typ := col.DatabaseTypeName()
		if typ == "" {
			return set, fmt.Errorf("unknown SQL type in column %d", i)
		}
		set.Types = append(set.Types, typ)
		ptrs[i] = &raw[i]
	}
	for rows.Next() {
		if len(set.Rows) >= maxRows {
			return set, fmt.Errorf("result exceeds row limit %d", maxRows)
		}
		if err := rows.Scan(ptrs...); err != nil {
			return set, err
		}
		r := make([]Cell, len(cols))
		for j, v := range raw {
			r[j], err = cell(set.Types[j], v)
			if err != nil {
				return set, err
			}
			maxBytes -= len(r[j].Value) + len(r[j].Type) + 1
			if maxBytes < 0 {
				return set, fmt.Errorf("result exceeds byte limit")
			}
		}
		set.Rows = append(set.Rows, r)
	}
	return set, rows.Err()
}

// Mismatch describes the first positional or multiplicity difference.
type Mismatch struct {
	Kind    string   `json:"kind"`
	Index   int      `json:"index"`
	Q1Row   []Cell   `json:"q1_row,omitempty"`
	Q2Row   []Cell   `json:"q2_row,omitempty"`
	Q1Count int      `json:"q1_count"`
	Q2Count int      `json:"q2_count"`
	Q1Types []string `json:"q1_types,omitempty"`
	Q2Types []string `json:"q2_types,omitempty"`
	Q1Err   string   `json:"q1_err,omitempty"`
	Q2Err   string   `json:"q2_err,omitempty"`
}

// Compare returns nil only for matching, complete result sets. Neither input
// is sorted or mutated. Bag keys encode typed values, not display strings.
func Compare(a, b ResultSet, ordered bool) (*Mismatch, error) {
	if a.Err != nil && b.Err != nil {
		return nil, fmt.Errorf("both queries failed: q1: %v; q2: %v", a.Err, b.Err)
	}
	for _, err := range []error{a.Err, b.Err} {
		// The legacy CompareOutcomes API also accepts plain runtime errors.
		if err != nil && !runtimeError(err) && err.Error() != "integer out of range" && err.Error() != "division by zero" {
			return nil, fmt.Errorf("unclassified query failure: %w", err)
		}
	}
	if a.Err != nil {
		return &Mismatch{Kind: "runtime_error", Q1Err: a.Err.Error()}, nil
	}
	if b.Err != nil {
		return &Mismatch{Kind: "runtime_error", Q2Err: b.Err.Error()}, nil
	}
	if !slices.Equal(a.Types, b.Types) {
		return &Mismatch{Kind: "column_types", Q1Types: a.Types, Q2Types: b.Types}, nil
	}
	if ordered {
		for i := range max(len(a.Rows), len(b.Rows)) {
			if i == len(a.Rows) {
				return &Mismatch{Kind: "ordered", Index: i, Q2Row: b.Rows[i], Q2Count: 1}, nil
			}
			if i == len(b.Rows) {
				return &Mismatch{Kind: "ordered", Index: i, Q1Row: a.Rows[i], Q1Count: 1}, nil
			}
			if !slices.Equal(a.Rows[i], b.Rows[i]) {
				return &Mismatch{Kind: "ordered", Index: i, Q1Row: a.Rows[i], Q2Row: b.Rows[i], Q1Count: 1, Q2Count: 1}, nil
			}
		}
		return nil, nil
	}
	counts := make(map[string]*Mismatch)
	var firstSeen []*Mismatch
	for side, set := range []ResultSet{a, b} {
		for _, row := range set.Rows {
			key, err := json.Marshal(row)
			if err != nil {
				return nil, err
			}
			m := counts[string(key)]
			if m == nil {
				m = &Mismatch{Kind: "multiplicity"}
				counts[string(key)] = m
				firstSeen = append(firstSeen, m)
			}
			if side == 0 {
				m.Q1Count++
				m.Q1Row = row
			} else {
				m.Q2Count++
				m.Q2Row = row
			}
		}
	}
	for _, m := range firstSeen {
		if m.Q1Count != m.Q2Count {
			return m, nil
		}
	}
	return nil, nil
}
