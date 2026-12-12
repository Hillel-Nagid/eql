package frontend

import (
	"encoding/json"
	"fmt"
	"regexp"
	"strconv"
	"strings"
	"unicode/utf8"

	"github.com/pingcap/tidb/pkg/parser/ast"
	"github.com/pingcap/tidb/pkg/parser/test_driver"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

type jsonTableColumn struct {
	attr ir.Attr
	path string // empty for FOR ORDINALITY
	size int
}

// TiDB's grammar does not include JSON_TABLE. Recognize a closed subset,
// leaving the document expression in a derived SELECT so that the SQL parser
// handles string escapes, parameter numbering, aliases and joins as usual.
const mysqlString = `'(?:[^'\\]|''|\\.)*'`

var (
	mysqlJSONToken = regexp.MustCompile(`(?is)` + mysqlString + `|"(?:[^"\\]|""|\\.)*"|` + "`(?:[^`]|``)*`" + `|/\*.*?\*/|(?:--\s|#)[^\n]*|[a-z_$0-9]+`)
	jsonTableStart = regexp.MustCompile(`(?is)^json_table\s*\(\s*(\?|cast\s*\(\s*\?\s+as\s+json\s*\)|` + mysqlString + `)\s*,\s*'\$\[\*\]'\s+columns\s*\(\s*`)
	jsonColumn     = regexp.MustCompile(`(?i)^([a-z_][a-z0-9_]*|` + "`[a-z_][a-z0-9_]*`" + `)\s+(?:for\s+ordinality|(int|integer|bigint|varchar\s*\(\s*([0-9]+)\s*\))\s+path\s+'(\$(?:\.[a-z_][a-z0-9_]*)?)')\s*(,\s*|\)\s*\))`)
)

func rewriteJSONTables(sql string) (string, map[string][]jsonTableColumn, error) {
	const prefix = "__eql_json_table_"
	if strings.Contains(strings.ToLower(sql), prefix) {
		return "", nil, fmt.Errorf("reserved JSON_TABLE marker in query")
	}
	tables := make(map[string][]jsonTableColumn)
	var out strings.Builder
	end := 0
	for _, pos := range mysqlJSONToken.FindAllStringIndex(sql, -1) {
		start := pos[0]
		if start < end || !strings.EqualFold(sql[start:pos[1]], "json_table") {
			continue
		}
		match := jsonTableStart.FindStringSubmatch(sql[start:])
		if match == nil {
			return "", nil, fmt.Errorf("JSON_TABLE requires a JSON array literal or parameter and root path '$[*]'")
		}
		out.WriteString(sql[end:start])
		end = start + len(match[0])
		var cols []jsonTableColumn
		names := make(map[string]bool)
		for {
			m := jsonColumn.FindStringSubmatch(sql[end:])
			if m == nil {
				return "", nil, fmt.Errorf("expected FOR ORDINALITY or a scalar INT, BIGINT or VARCHAR(n) PATH column")
			}
			name := strings.ToLower(strings.Trim(m[1], "`"))
			if names[name] {
				return "", nil, fmt.Errorf("duplicate JSON_TABLE column %q", name)
			}
			names[name] = true
			col := jsonTableColumn{attr: ir.Attr{Name: name, Type: schema.TypeInt}, path: m[4]}
			if col.path != "" {
				col.attr.Nullable = true
				col.attr.BitWidth, _, _ = schema.ParseNumericSpec(m[2])
				if m[3] != "" {
					col.attr.Type = schema.TypeString
					col.size, _ = strconv.Atoi(m[3])
					if col.size < 1 || col.size > 65535 {
						return "", nil, fmt.Errorf("unsupported JSON_TABLE VARCHAR length")
					}
				}
			}
			cols = append(cols, col)
			end += len(m[0])
			if m[5][0] == ')' {
				break
			}
		}
		marker := prefix + strconv.Itoa(len(tables))
		tables[marker] = cols
		doc := match[1]
		if strings.HasPrefix(strings.ToLower(doc), "cast") {
			doc = "?"
		}
		fmt.Fprintf(&out, "(SELECT %s AS %s)", doc, marker)
	}
	out.WriteString(sql[end:])
	return out.String(), tables, nil
}

func (l *mysqlLowerer) lowerJSONTable(alias string, doc ast.ExprNode, cols []jsonTableColumn) ir.Query {
	reject := func(reason string) ir.Query {
		l.addBlocking(CodeSetReturningFunc, CategoryUnsupported, "JSON_TABLE", reason, "")
		return nil
	}
	if alias == "" {
		return reject("JSON_TABLE needs a table alias")
	}
	attrs := make([]ir.Attr, len(cols))
	for i, col := range cols {
		attrs[i] = col.attr
		attrs[i].Table = alias
	}
	if pm, ok := doc.(*test_driver.ParamMarkerExpr); ok {
		// The symbolic domain is homogeneous, already typed scalar arrays.
		// Only exact scalar projection is modeled, not arbitrary JSON coercion.
		value := -1
		for i, col := range cols {
			if col.path == "" {
				continue
			}
			if value >= 0 || col.path != "$" || col.size != 0 {
				return reject("symbolic JSON_TABLE supports one INT or BIGINT PATH '$' column and optional ordinality")
			}
			value = i
		}
		if value < 0 {
			return reject("symbolic JSON_TABLE needs a scalar PATH '$' column")
		}
		l.addCaveat("JSON_TABLE_PARAMETER_DOMAIN", CategoryLimitation, "JSON_TABLE",
			"JSON_TABLE parameters model bounded arrays of in-range integers and JSON nulls, without coercions; SQL NULL produces no rows", "")
		p := l.makeMySQLParamRef(pm)
		p.Type, p.BitWidth, p.IsArray = attrs[value].Type, attrs[value].BitWidth, true
		scan := &ir.ArrayScan{Inputs: []ir.ArrayInput{{Param: p}}, Attrs: []ir.Attr{attrs[value]}, Ordinality: len(cols) > 1}
		if !scan.Ordinality {
			return scan
		}
		scan.Attrs = append(scan.Attrs, ir.Attr{Type: schema.TypeInt})
		proj := &ir.Project{Input: scan, Attrs: attrs}
		for i, a := range attrs {
			index := 1
			if i == value {
				index = 0
			}
			proj.Items = append(proj.Items, ir.ProjectItem{Expr: &ir.ColRef{Index: index, Type: a.Type}, Type: a.Type, Alias: a.Name})
		}
		return proj
	}
	lit, ok := doc.(*test_driver.ValueExpr)
	if !ok || lit.Datum.Kind() != test_driver.KindString {
		return reject("unsupported JSON_TABLE document")
	}
	raw := strings.TrimSpace(lit.Datum.GetString())
	var items []any
	dec := json.NewDecoder(strings.NewReader(raw))
	dec.UseNumber()
	if !strings.HasPrefix(raw, "[") || !json.Valid([]byte(raw)) || dec.Decode(&items) != nil {
		return reject("JSON_TABLE requires a valid JSON array")
	}
	out := &ir.Values{Alias: alias, Attrs: attrs}
	for i, item := range items {
		row := make([]ir.Expr, len(cols))
		for j, col := range cols {
			value := item
			if col.path == "" {
				row[j] = &ir.Literal{Type: schema.TypeInt, IntVal: int64(i + 1)}
				continue
			}
			if col.path != "$" {
				obj, _ := item.(map[string]any)
				value = obj[col.path[2:]]
			}
			v := &ir.Literal{Type: col.attr.Type, IsNull: value == nil}
			if value != nil && v.Type == schema.TypeString {
				v.StrVal, ok = value.(string)
				if !ok || utf8.RuneCountInString(v.StrVal) > col.size {
					return reject("JSON_TABLE string coercion or truncation is not supported")
				}
			} else if value != nil {
				num, ok := value.(json.Number)
				n, err := strconv.ParseInt(num.String(), 10, col.attr.BitWidth)
				if !ok || err != nil {
					return reject("JSON_TABLE requires an in-range integer without coercion")
				}
				v.IntVal = n
			}
			row[j] = v
		}
		out.Rows = append(out.Rows, row)
	}
	return out
}
