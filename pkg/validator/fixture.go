package validator

import (
	"context"
	"database/sql"
	"encoding/json"
	"fmt"
	"math/big"
	"strconv"
	"strings"
	"time"

	"eql/pkg/dialect"
	"eql/pkg/schema"
	"eql/pkg/smt"
)

func checkTables(s *schema.Schema, tables []smt.CounterexampleTable) error {
	seen := make(map[string]bool)
	for _, t := range tables {
		name := strings.ToLower(t.Table)
		def, ok := s.TableByName(name)
		if !ok || seen[name] || len(t.Columns) == 0 || len(def.Columns) != len(t.Columns) {
			return fmt.Errorf("missing, incomplete or duplicate fixture table %q", name)
		}
		seen[name] = true
		cols := make(map[string]bool)
		for _, c := range t.Columns {
			if _, _, ok := def.ColumnByName(c); !ok || cols[strings.ToLower(c)] {
				return fmt.Errorf("invalid column %s.%s", name, c)
			}
			cols[strings.ToLower(c)] = true
		}
		for _, row := range t.Rows {
			if len(row) != len(t.Columns) {
				return fmt.Errorf("incomplete row in %s", name)
			}
		}
	}
	return nil
}

type fixtureConn interface {
	ExecContext(context.Context, string, ...any) (sql.Result, error)
	QueryContext(context.Context, string, ...any) (*sql.Rows, error)
}

func populate(ctx context.Context, conn fixtureConn, d dialect.Dialect, s *schema.Schema, tables []smt.CounterexampleTable) error {
	for _, t := range OrderTablesForInsert(tables, s) {
		cols := make([]string, len(t.Columns))
		positions := make([]string, len(t.Columns))
		def, _ := s.TableByName(t.Table)
		for i, c := range t.Columns {
			cols[i] = ident(d, c)
			positions[i] = "?"
			if d == dialect.Postgres {
				positions[i] = "$" + strconv.Itoa(i+1)
			}
		}
		names := strings.Join(cols, ", ")
		stmt := "INSERT INTO " + ident(d, def.Name) + " (" + names + ") VALUES (" + strings.Join(positions, ", ") + ")"
		expected := make(map[string]int)
		for _, row := range t.Rows {
			key, err := fixtureKey(def, t.Columns, row)
			if err != nil {
				return err
			}
			expected[key]++
			args := make([]any, len(row))
			for i, v := range row {
				if n, ok := v.(json.Number); ok {
					args[i] = n.String()
				} else {
					args[i] = v
				}
			}
			if _, err := conn.ExecContext(ctx, stmt, args...); err != nil {
				return fmt.Errorf("insert %s: %w", t.Table, insertFailure(err))
			}
		}
		// Replay is evidence about the supplied model only if every row
		// actually survived SQL casts, rounding and defaults unchanged.
		rows, err := conn.QueryContext(ctx, "SELECT "+names+" FROM "+ident(d, def.Name))
		if err != nil {
			return err
		}
		err = verifyStored(rows, def, t.Columns, expected)
		rows.Close()
		if err != nil {
			return err
		}
	}
	return nil
}

func verifyStored(rows *sql.Rows, def *schema.Table, columns []string, expected map[string]int) error {
	raw := make([]any, len(columns))
	ptrs := make([]any, len(columns))
	for i := range raw {
		ptrs[i] = &raw[i]
	}
	for rows.Next() {
		if err := rows.Scan(ptrs...); err != nil {
			return err
		}
		key, err := fixtureKey(def, columns, raw)
		if err != nil {
			return err
		}
		if expected[key] == 0 {
			return fmt.Errorf("database changed a fixture value in %s", def.Name)
		}
		expected[key]--
	}
	if err := rows.Err(); err != nil {
		return err
	}
	for _, n := range expected {
		if n != 0 {
			return fmt.Errorf("database lost fixture rows in %s", def.Name)
		}
	}
	return nil
}

func fixtureKey(def *schema.Table, columns []string, row []any) (string, error) {
	var b strings.Builder
	for i, x := range row {
		if x == nil {
			b.WriteByte('N')
			continue
		}
		col, _, _ := def.ColumnByName(columns[i])
		var text string
		switch v := x.(type) {
		case []byte:
			text = string(v)
		case string:
			text = v
		case time.Time:
			text = v.UTC().Format(time.RFC3339Nano)
		case bool, int, int64, uint64, float32, float64, json.Number:
			text = fmt.Sprint(v)
		default:
			return "", fmt.Errorf("cannot replay fixture type %T", v)
		}
		switch col.Type {
		case schema.TypeInt, schema.TypeFloat:
			n, ok := new(big.Rat).SetString(text)
			if !ok || (col.Type == schema.TypeInt && !n.IsInt()) {
				return "", fmt.Errorf("invalid number for %s.%s", def.Name, col.Name)
			}
			text = n.RatString()
		case schema.TypeBool:
			switch text {
			case "false", "0":
				text = "0"
			case "true", "1":
				text = "1"
			default:
				return "", fmt.Errorf("invalid boolean for %s.%s", def.Name, col.Name)
			}
		case schema.TypeDate, schema.TypeTimestamp:
			var parsed time.Time
			var err error
			for _, layout := range []string{time.RFC3339Nano, time.DateTime, time.DateOnly, "2006-01-02T15:04:05", "2006-01-02 15:04:05Z07:00"} {
				parsed, err = time.Parse(layout, text)
				if err == nil {
					break
				}
			}
			if err != nil {
				return "", err
			}
			text = parsed.UTC().Format(time.RFC3339Nano)
		case schema.TypeString:
		default:
			return "", fmt.Errorf("unsupported fixture type %q", col.RawType)
		}
		fmt.Fprintf(&b, "%d:%s", len(text), text)
	}
	return b.String(), nil
}
