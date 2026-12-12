package frontend

import (
	"fmt"
	"strconv"
	"strings"
	"unicode"

	"eql/pkg/dialect"
	"eql/pkg/ir"
	"eql/pkg/schema"
)

// ParamMeta describes metadata extracted for a query parameter before SQL parsing.
type ParamMeta struct {
	Name     string // canonical identifier (e.g. "$1", "card_uuid", "p1")
	Index    int    // 1-based placeholder index in the rewritten SQL
	Nullable bool   // true unless explicitly non-null (e.g. sqlc.arg)
	IsArray  bool   // true for sqlc.slice(...) or array-typed params
}

// PreprocessParams rewrites sqlc macros (sqlc.arg, sqlc.narg, sqlc.slice) and :named
// parameters into native dialect placeholders ($N for Postgres, ? for MySQL) while
// preserving string literals, quoted identifiers, casts (::type), and SQL comments.
func PreprocessParams(d dialect.Dialect, sql string) (string, map[int]ParamMeta) {
	meta := make(map[int]ParamMeta)

	// Pass 1 (Postgres only): find highest existing positional $N so generated placeholders never collide.
	maxPos := 0
	if d == dialect.Postgres {
		scanSQL(sql, func(i int) int {
			if sql[i] == '$' && i+1 < len(sql) && isDigit(sql[i+1]) {
				j := i + 1
				for j < len(sql) && isDigit(sql[j]) {
					j++
				}
				if n, err := strconv.Atoi(sql[i+1 : j]); err == nil && n > maxPos {
					maxPos = n
				}
				return j
			}
			return i + 1
		})
	}

	var out strings.Builder
	out.Grow(len(sql) + 16)

	pgNameToIdx := make(map[string]int)
	nextPGIdx := maxPos + 1
	mysqlSeq := 0

	emitParam := func(name string, nullable, isArray bool) {
		canonical := strings.ToLower(strings.TrimSpace(name))
		if d == dialect.Postgres {
			idx, ok := pgNameToIdx[canonical]
			if !ok {
				idx = nextPGIdx
				nextPGIdx++
				pgNameToIdx[canonical] = idx
				meta[idx] = ParamMeta{
					Name:     canonical,
					Index:    idx,
					Nullable: nullable,
					IsArray:  isArray,
				}
			} else {
				m := meta[idx]
				if isArray {
					m.IsArray = true
				}
				// A repeated arg must not erase an explicit narg occurrence.
				m.Nullable = m.Nullable || nullable
				meta[idx] = m
			}
			fmt.Fprintf(&out, "$%d", idx)
			return
		}
		// MySQL: positional '?'
		mysqlSeq++
		meta[mysqlSeq] = ParamMeta{
			Name:     canonical,
			Index:    mysqlSeq,
			Nullable: nullable,
			IsArray:  isArray,
		}
		out.WriteByte('?')
	}

	i := 0
	n := len(sql)
	for i < n {
		c := sql[i]

		// Line comment -- ...
		if c == '-' && i+1 < n && sql[i+1] == '-' {
			start := i
			i += 2
			for i < n && sql[i] != '\n' {
				i++
			}
			out.WriteString(sql[start:i])
			continue
		}
		// Block comment /* ... */
		if c == '/' && i+1 < n && sql[i+1] == '*' {
			start := i
			i += 2
			for i+1 < n && !(sql[i] == '*' && sql[i+1] == '/') {
				i++
			}
			if i+1 < n {
				i += 2
			}
			out.WriteString(sql[start:i])
			continue
		}
		// Single-quoted string literal
		if c == '\'' {
			start := i
			i++
			for i < n {
				if sql[i] == '\'' {
					i++
					if i < n && sql[i] == '\'' {
						i++
						continue
					}
					break
				}
				if d == dialect.MySQL && sql[i] == '\\' && i+1 < n {
					i += 2
					continue
				}
				i++
			}
			out.WriteString(sql[start:i])
			continue
		}
		// Double-quoted identifier
		if c == '"' {
			start := i
			i++
			for i < n {
				if sql[i] == '"' {
					i++
					if i < n && sql[i] == '"' {
						i++
						continue
					}
					break
				}
				i++
			}
			out.WriteString(sql[start:i])
			continue
		}
		// Backtick identifier (MySQL)
		if c == '`' {
			start := i
			i++
			for i < n {
				if sql[i] == '`' {
					i++
					if i < n && sql[i] == '`' {
						i++
						continue
					}
					break
				}
				i++
			}
			out.WriteString(sql[start:i])
			continue
		}
		// Postgres dollar-quoted string $tag$...$tag$
		if d == dialect.Postgres && c == '$' {
			if tagEnd, ok := matchDollarTag(sql, i); ok {
				tag := sql[i : tagEnd+1]
				closePos := strings.Index(sql[tagEnd+1:], tag)
				if closePos >= 0 {
					end := tagEnd + 1 + closePos + len(tag)
					out.WriteString(sql[i:end])
					i = end
					continue
				}
			}
		}

		// Native MySQL '?' parameter marker
		if d == dialect.MySQL && c == '?' {
			mysqlSeq++
			meta[mysqlSeq] = ParamMeta{
				Name:     fmt.Sprintf("$%d", mysqlSeq),
				Index:    mysqlSeq,
				Nullable: true,
			}
			out.WriteByte('?')
			i++
			continue
		}

		// sqlc.arg(...) / sqlc.narg(...) / sqlc.slice(...)
		if (c == 's' || c == 'S') && (i == 0 || !isIdentChar(sql[i-1])) {
			if kind, paramName, endIdx, ok := matchSqlcMacro(sql, i); ok {
				switch kind {
				case "arg":
					emitParam(paramName, false, false)
				case "narg":
					emitParam(paramName, true, false)
				case "slice":
					emitParam(paramName, false, true)
				}
				i = endIdx
				continue
			}
		}

		// Named parameter :foo (must NOT be ::type cast and must NOT follow an identifier char)
		if c == ':' {
			if i+1 < n && sql[i+1] == ':' {
				out.WriteString("::")
				i += 2
				continue
			}
			if (i == 0 || (!isIdentChar(sql[i-1]) && sql[i-1] != ':')) && i+1 < n && isIdentStart(sql[i+1]) {
				j := i + 2
				for j < n && isIdentChar(sql[j]) {
					j++
				}
				name := sql[i+1 : j]
				emitParam(name, true, false)
				i = j
				continue
			}
		}

		out.WriteByte(c)
		i++
	}

	if d == dialect.MySQL {
		// Repeated named macros have separate positional markers in MySQL.
		nullable := make(map[string]bool)
		for _, m := range meta {
			nullable[m.Name] = nullable[m.Name] || m.Nullable
		}
		for i, m := range meta {
			m.Nullable = nullable[m.Name]
			meta[i] = m
		}
	}
	return out.String(), meta
}

func scanSQL(sql string, onCode func(i int) int) {
	i := 0
	n := len(sql)
	for i < n {
		c := sql[i]
		if c == '-' && i+1 < n && sql[i+1] == '-' {
			for i < n && sql[i] != '\n' {
				i++
			}
			continue
		}
		if c == '/' && i+1 < n && sql[i+1] == '*' {
			i += 2
			for i+1 < n && !(sql[i] == '*' && sql[i+1] == '/') {
				i++
			}
			if i+1 < n {
				i += 2
			}
			continue
		}
		if c == '\'' || c == '"' || c == '`' {
			q := c
			i++
			for i < n {
				if sql[i] == q {
					i++
					if i < n && sql[i] == q {
						i++
						continue
					}
					break
				}
				i++
			}
			continue
		}
		i = onCode(i)
	}
}

func matchSqlcMacro(sql string, start int) (kind, name string, endIdx int, ok bool) {
	rest := sql[start:]
	lower := strings.ToLower(rest)
	var prefixLen int
	switch {
	case strings.HasPrefix(lower, "sqlc.narg("):
		kind = "narg"
		prefixLen = len("sqlc.narg(")
	case strings.HasPrefix(lower, "sqlc.arg("):
		kind = "arg"
		prefixLen = len("sqlc.arg(")
	case strings.HasPrefix(lower, "sqlc.slice("):
		kind = "slice"
		prefixLen = len("sqlc.slice(")
	default:
		return "", "", start, false
	}
	j := start + prefixLen
	for j < len(sql) && (sql[j] == ' ' || sql[j] == '\t') {
		j++
	}
	if j >= len(sql) {
		return "", "", start, false
	}
	if sql[j] == '\'' || sql[j] == '"' {
		q := sql[j]
		j++
		nameStart := j
		for j < len(sql) && sql[j] != q {
			j++
		}
		if j >= len(sql) {
			return "", "", start, false
		}
		name = sql[nameStart:j]
		j++ // skip closing quote
	} else {
		nameStart := j
		for j < len(sql) && isIdentChar(sql[j]) {
			j++
		}
		name = sql[nameStart:j]
	}
	for j < len(sql) && (sql[j] == ' ' || sql[j] == '\t') {
		j++
	}
	if j >= len(sql) || sql[j] != ')' || name == "" {
		return "", "", start, false
	}
	return kind, name, j + 1, true
}

func matchDollarTag(sql string, start int) (int, bool) {
	// $tag$ where tag is empty or starts with letter/underscore (not $1 positional param).
	if start+1 >= len(sql) {
		return 0, false
	}
	if sql[start+1] == '$' {
		return start + 1, true
	}
	if !isIdentStart(sql[start+1]) {
		return 0, false
	}
	j := start + 2
	for j < len(sql) && isIdentChar(sql[j]) {
		j++
	}
	if j < len(sql) && sql[j] == '$' {
		return j, true
	}
	return 0, false
}

func isDigit(b byte) bool {
	return b >= '0' && b <= '9'
}

func isIdentStart(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || b == '_'
}

func isIdentChar(b byte) bool {
	return isIdentStart(b) || isDigit(b)
}

// isISOTimestamp reports whether s looks like an ISO-8601 / SQL timestamp literal
// such as "2022-01-02 00:00:00", "2022-01-02 00:00:00.123456", or "2022-01-02T00:00:00Z".
func isISOTimestamp(s string) bool {
	if len(s) < 19 || !isISODate(s[:10]) {
		return false
	}
	if s[10] != ' ' && s[10] != 'T' && s[10] != 't' {
		return false
	}
	if !isDigit(s[11]) || !isDigit(s[12]) || s[13] != ':' || !isDigit(s[14]) || !isDigit(s[15]) || s[16] != ':' || !isDigit(s[17]) || !isDigit(s[18]) {
		return false
	}
	// Remainder (optional fractional seconds and/or timezone) must only contain digits, '.', '+', '-', ':', 'Z', 'z', ' '.
	for i := 19; i < len(s); i++ {
		r := rune(s[i])
		if !unicode.IsDigit(r) && r != '.' && r != '+' && r != '-' && r != ':' && r != 'Z' && r != 'z' && r != ' ' {
			return false
		}
	}
	return true
}

// ParameterInput describes the domain inferred from one query, before remapping.
type ParameterInput struct {
	ir.ParamRef
	LimitOrOffset         bool
	RecommendedArrayBound int64
	incompatible          bool
	usedAsScalar          bool
}

// InferParams infers types separately so a rewrite cannot narrow the original
// parameter domain (including nullability, integer width, or collation).
func InferParams(q ir.Query) map[string]*ParameterInput {
	info, _ := inferParams(q)
	return info
}

func inferParams(q ir.Query) (map[string]*ParameterInput, error) {
	var arrayErr error
	info := make(map[string]*ParameterInput)
	record := func(name string, tp schema.DataType, bw, prec, scale int, coll string, unsigned bool) {
		key := strings.ToLower(name)
		pi, ok := info[key]
		if !ok {
			pi = &ParameterInput{ParamRef: ir.ParamRef{Name: key, Type: schema.TypeUnknown}}
			info[key] = pi
		}
		if pi.Type == schema.TypeUnknown && tp != schema.TypeUnknown {
			pi.Type = tp
		} else if tp != schema.TypeUnknown && pi.Type != tp && pi.IsArray {
			pi.incompatible = true
		}
		if pi.BitWidth == 0 && bw > 0 {
			pi.BitWidth, pi.Unsigned = bw, unsigned
		}
		if pi.Precision == 0 && prec > 0 {
			pi.Precision = prec
			pi.Scale = scale
		}
		if pi.Collation == "" && coll != "" {
			pi.Collation = coll
		}
	}
	recordUse := func(name string, nullable, array bool) {
		pi := info[strings.ToLower(name)]
		pi.Nullable = pi.Nullable || nullable
		pi.usedAsScalar = pi.usedAsScalar || !array
		pi.IsArray = pi.IsArray || array
	}

	exprMeta := func(e ir.Expr) (schema.DataType, int, int, int, string, bool) {
		switch n := e.(type) {
		case *ir.ColRef:
			return n.Type, n.BitWidth, n.Precision, n.Scale, n.Collation, n.Unsigned
		case *ir.ParamRef:
			return n.Type, n.BitWidth, n.Precision, n.Scale, n.Collation, n.Unsigned
		case *ir.CastExpr:
			return n.TargetType, n.BitWidth, n.Precision, n.Scale, "", n.Unsigned
		default:
			if e != nil {
				return e.ExprType(), 0, 0, 0, "", false
			}
			return schema.TypeUnknown, 0, 0, 0, "", false
		}
	}
	infer := func(name string, e ir.Expr) {
		tp, bw, pr, sc, co, unsigned := exprMeta(e)
		record(name, tp, bw, pr, sc, co, unsigned)
	}

	var collectExpr func(ex ir.Expr)
	var collectOutput func(ex ir.Expr)
	var collectQuery func(q ir.Query)

	arrayThreshold := func(left, right ir.Expr) {
		array, ok := left.(*ir.ArrayCardinalityExpr)
		literal, constant := right.(*ir.Literal)
		if !ok || !constant || literal.Type != schema.TypeInt || literal.IsNull || literal.IntVal < 0 {
			return
		}
		if p := info[strings.ToLower(array.ArrayParam)]; p != nil {
			p.RecommendedArrayBound = max(p.RecommendedArrayBound, addThreshold(literal.IntVal, 1))
		}
	}

	collectExpr = func(ex ir.Expr) {
		if ex != nil && ir.IsCollection(ex.ExprType()) {
			arrayErr = fmt.Errorf("ordered collection results support projection and NULL tests only")
			return
		}
		collectOutput(ex)
	}
	collectOutput = func(ex ir.Expr) {
		if ex == nil {
			return
		}
		switch n := ex.(type) {
		case *ir.ParamRef:
			infer(n.Name, n)
			recordUse(n.Name, n.Nullable, n.IsArray)
		case *ir.CastExpr:
			if p, ok := n.Arg.(*ir.ParamRef); ok {
				infer(p.Name, n)
			}
			collectExpr(n.Arg)
		case *ir.BinaryExpr:
			if p, ok := n.Left.(*ir.ParamRef); ok {
				infer(p.Name, n.Right)
			}
			if p, ok := n.Right.(*ir.ParamRef); ok {
				infer(p.Name, n.Left)
			}
			collectExpr(n.Left)
			collectExpr(n.Right)
			arrayThreshold(n.Left, n.Right)
			arrayThreshold(n.Right, n.Left)
		case *ir.UnaryExpr:
			if n.Op == ir.UnaryIsNull || n.Op == ir.UnaryIsNotNull {
				collectOutput(n.Arg)
			} else {
				collectExpr(n.Arg)
			}
		case *ir.CaseExpr:
			for _, w := range n.Whens {
				collectExpr(w.Cond)
				collectExpr(w.Result)
			}
			collectExpr(n.Else)
		case *ir.CoalesceExpr:
			var first ir.Expr
			for _, a := range n.Args {
				if _, isP := a.(*ir.ParamRef); !isP && a.ExprType() != schema.TypeUnknown {
					first = a
					break
				}
			}
			for _, a := range n.Args {
				if p, ok := a.(*ir.ParamRef); ok && first != nil {
					infer(p.Name, first)
				}
				collectExpr(a)
			}
		case *ir.NullIfExpr:
			if p, ok := n.Left.(*ir.ParamRef); ok {
				infer(p.Name, n.Right)
			}
			if p, ok := n.Right.(*ir.ParamRef); ok {
				infer(p.Name, n.Left)
			}
			collectExpr(n.Left)
			collectExpr(n.Right)
		case *ir.RoundExpr:
			collectExpr(n.Arg)
		case *ir.WindowExpr:
			if p, ok := n.Default.(*ir.ParamRef); ok {
				infer(p.Name, n.Arg)
			}
			collectExpr(n.Arg)
			collectExpr(n.Default)
			for _, p := range n.PartitionBy {
				collectExpr(p)
			}
			for _, o := range n.OrderBy {
				collectExpr(o.Expr)
			}
		case *ir.InListExpr:
			for _, it := range n.List {
				if p, ok := it.(*ir.ParamRef); ok && n.Expr.ExprType() != schema.TypeUnknown {
					infer(p.Name, n.Expr)
				}
				collectExpr(it)
			}
			collectExpr(n.Expr)
		case *ir.InSubqueryExpr:
			for _, attr := range n.Subquery.OutputAttrs() {
				if ir.IsCollection(attr.Type) {
					arrayErr = fmt.Errorf("IN with collection results is not supported")
				}
			}
			for _, e := range n.Exprs {
				collectExpr(e)
			}
			collectQuery(n.Subquery)
		case *ir.ExistsExpr:
			collectQuery(n.Subquery)
		case *ir.ScalarSubqueryExpr:
			collectQuery(n.Subquery)
		case *ir.AggExpr:
			collectExpr(n.Arg)
			collectExpr(n.Filter)
			for _, key := range n.OrderBy {
				collectExpr(key.Expr)
			}
		case *ir.ArrayAnyExpr:
			if n.ElemType == schema.TypeUnknown && n.Elem != nil {
				n.ElemType = n.Elem.ExprType()
			}
			record(n.ArrayParam, n.ElemType, n.BitWidth, 0, 0, "", false)
			recordUse(n.ArrayParam, n.Nullable, true)
			collectExpr(n.Elem)
		case *ir.ArrayCardinalityExpr:
			record(n.ArrayParam, n.ElemType, n.BitWidth, 0, 0, "", false)
			recordUse(n.ArrayParam, n.Nullable, true)
		case *ir.FuncExpr:
			for _, a := range n.Args {
				collectExpr(a)
			}
		}
	}

	collectQuery = func(q ir.Query) {
		if q == nil {
			return
		}
		switch n := q.(type) {
		case *ir.ArrayScan:
			for _, input := range n.Inputs {
				if p := input.Param; p != nil {
					key := strings.ToLower(p.Name)
					if prev := info[key]; prev != nil && prev.Type != schema.TypeUnknown && (prev.Type != p.Type || prev.BitWidth > 0 && p.BitWidth > 0 && prev.BitWidth != p.BitWidth) {
						prev.incompatible = true
					}
					infer(p.Name, p)
					recordUse(p.Name, p.Nullable, true)
				}
				for _, el := range input.Elements {
					collectExpr(el)
				}
			}
		case *ir.Values:
			for _, row := range n.Rows {
				for _, e := range row {
					collectExpr(e)
				}
			}
		case *ir.Filter:
			collectQuery(n.Input)
			collectExpr(n.Pred)
		case *ir.Project:
			collectQuery(n.Input)
			for _, it := range n.Items {
				collectOutput(it.Expr)
			}
		case *ir.Rename:
			collectQuery(n.Input)
		case *ir.Join:
			collectQuery(n.Left)
			collectQuery(n.Right)
			collectExpr(n.On)
		case *ir.Aggregate:
			collectQuery(n.Input)
			for _, g := range n.GroupBy {
				collectExpr(g)
			}
			collectExpr(n.Having)
			for _, it := range n.Items {
				collectOutput(it.Expr)
			}
		case *ir.SetOp:
			for i, attr := range n.Left.OutputAttrs() {
				r := n.Right.OutputAttrs()[i].Type
				if (ir.IsCollection(attr.Type) || ir.IsCollection(r)) && attr.Type != r {
					arrayErr = fmt.Errorf("incompatible collection results in set operation")
				}
			}
			collectQuery(n.Left)
			collectQuery(n.Right)
		case *ir.With:
			for _, c := range n.CTEs {
				collectQuery(c.Query)
			}
			collectQuery(n.Main)
		case *ir.Sort:
			collectQuery(n.Input)
			for _, k := range n.Keys {
				collectExpr(k.Expr)
			}
		case *ir.Limit:
			collectQuery(n.Input)
			if p, ok := n.CountExpr.(*ir.ParamRef); ok {
				record(p.Name, schema.TypeInt, 64, 0, 0, "", false)
				info[strings.ToLower(p.Name)].LimitOrOffset = true
			}
			if p, ok := n.OffsetExpr.(*ir.ParamRef); ok {
				record(p.Name, schema.TypeInt, 64, 0, 0, "", false)
				info[strings.ToLower(p.Name)].LimitOrOffset = true
			}
			collectExpr(n.CountExpr)
			collectExpr(n.OffsetExpr)
		}
	}

	collectQuery(q)
	return info, arrayErr
}

// applyParams binds local placeholders to the supplied source parameters. It
// operates on IR nodes, never by replacing text in SQL literals or comments.
func applyParams(q ir.Query, info map[string]*ParameterInput) {
	if len(info) == 0 {
		return
	}

	// A node shared by SELECT and ORDER BY must only be renamed once.
	seen := make(map[ir.Expr]bool)
	var applyExpr func(ex ir.Expr)
	var applyQuery func(q ir.Query)

	applyExpr = func(ex ir.Expr) {
		if ex == nil || seen[ex] {
			return
		}
		seen[ex] = true
		switch n := ex.(type) {
		case *ir.ParamRef:
			if pi, ok := info[strings.ToLower(n.Name)]; ok {
				index := n.Index
				*n = pi.ParamRef
				n.Index = index
			}
		case *ir.ArrayAnyExpr:
			if pi, ok := info[strings.ToLower(n.ArrayParam)]; ok {
				n.ArrayParam, n.ElemType, n.Nullable, n.BitWidth = pi.Name, pi.Type, pi.Nullable, pi.BitWidth
			}
			applyExpr(n.Elem)
		case *ir.ArrayCardinalityExpr:
			if pi, ok := info[strings.ToLower(n.ArrayParam)]; ok {
				n.ArrayParam, n.ElemType, n.Nullable, n.BitWidth = pi.Name, pi.Type, pi.Nullable, pi.BitWidth
			}
		case *ir.UnaryExpr:
			applyExpr(n.Arg)
			if p, ok := n.Arg.(*ir.ParamRef); ok && p.IsArray && (n.Op == ir.UnaryIsNull || n.Op == ir.UnaryIsNotNull) {
				// NULL array and empty array are distinct. Cardinality is NULL
				// exactly for the former, and uses the same slots as ANY/ALL.
				n.Arg = &ir.ArrayCardinalityExpr{ArrayParam: p.Name, ElemType: p.Type, Nullable: p.Nullable}
			}
		case *ir.BinaryExpr:
			applyExpr(n.Left)
			applyExpr(n.Right)
		case *ir.CaseExpr:
			for _, w := range n.Whens {
				applyExpr(w.Cond)
				applyExpr(w.Result)
			}
			applyExpr(n.Else)
		case *ir.CoalesceExpr:
			for _, a := range n.Args {
				applyExpr(a)
			}
		case *ir.NullIfExpr:
			applyExpr(n.Left)
			applyExpr(n.Right)
		case *ir.CastExpr:
			applyExpr(n.Arg)
		case *ir.RoundExpr:
			applyExpr(n.Arg)
		case *ir.WindowExpr:
			applyExpr(n.Arg)
			applyExpr(n.Default)
			for _, p := range n.PartitionBy {
				applyExpr(p)
			}
			for _, o := range n.OrderBy {
				applyExpr(o.Expr)
			}
		case *ir.InListExpr:
			applyExpr(n.Expr)
			for _, it := range n.List {
				applyExpr(it)
			}
		case *ir.InSubqueryExpr:
			for _, e := range n.Exprs {
				applyExpr(e)
			}
			applyQuery(n.Subquery)
		case *ir.ExistsExpr:
			applyQuery(n.Subquery)
		case *ir.ScalarSubqueryExpr:
			applyQuery(n.Subquery)
		case *ir.AggExpr:
			applyExpr(n.Arg)
			applyExpr(n.Filter)
			for _, key := range n.OrderBy {
				applyExpr(key.Expr)
			}
		case *ir.FuncExpr:
			for _, a := range n.Args {
				applyExpr(a)
			}
		}
	}

	applyQuery = func(q ir.Query) {
		if q == nil {
			return
		}
		switch n := q.(type) {
		case *ir.ArrayScan:
			n.WalkInputs(applyExpr)
		case *ir.Values:
			for _, row := range n.Rows {
				for _, e := range row {
					applyExpr(e)
				}
			}
		case *ir.Filter:
			applyQuery(n.Input)
			applyExpr(n.Pred)
		case *ir.Project:
			applyQuery(n.Input)
			for i := range n.Items {
				applyExpr(n.Items[i].Expr)
				if n.Items[i].Type == schema.TypeUnknown {
					n.Items[i].Type = n.Items[i].Expr.ExprType()
				}
				if i < len(n.Attrs) && n.Attrs[i].Type == schema.TypeUnknown {
					n.Attrs[i].Type = n.Items[i].Type
				}
			}
		case *ir.Rename:
			applyQuery(n.Input)
		case *ir.Join:
			applyQuery(n.Left)
			applyQuery(n.Right)
			applyExpr(n.On)
		case *ir.Aggregate:
			applyQuery(n.Input)
			for _, g := range n.GroupBy {
				applyExpr(g)
			}
			applyExpr(n.Having)
			for i := range n.Items {
				applyExpr(n.Items[i].Expr)
			}
		case *ir.SetOp:
			applyQuery(n.Left)
			applyQuery(n.Right)
		case *ir.With:
			for _, c := range n.CTEs {
				applyQuery(c.Query)
			}
			applyQuery(n.Main)
		case *ir.Sort:
			applyQuery(n.Input)
			for _, k := range n.Keys {
				applyExpr(k.Expr)
			}
		case *ir.Limit:
			applyQuery(n.Input)
			applyExpr(n.CountExpr)
			applyExpr(n.OffsetExpr)
		}
	}

	applyQuery(q)
}

// ParameterBinder can refine the source domain and rename rewrite parameters
// before unification. Keys are local names, ParameterInput.Name is the bound name.
type ParameterBinder func(source, rewrite map[string]*ParameterInput) error

func unifyParamTypes(q1, q2 ir.Query, bind ParameterBinder) error {
	source, err := inferParams(q1)
	if err != nil {
		return err
	}
	rewrite, err := inferParams(q2)
	if err != nil {
		return err
	}
	for _, params := range []map[string]*ParameterInput{source, rewrite} {
		for name, p := range params {
			if p.incompatible || p.IsArray && p.usedAsScalar {
				return fmt.Errorf("incompatible array parameter %q", name)
			}
		}
	}
	if bind != nil {
		if err := bind(source, rewrite); err != nil {
			return err
		}
	}
	for _, p := range source {
		if p.Type == schema.TypeUnknown {
			p.Type = schema.TypeInt
		}
	}
	for name, p := range rewrite {
		if original := source[p.Name]; original != nil {
			if p.IsArray && p.Type != schema.TypeUnknown && p.Type != original.Type {
				return fmt.Errorf("incompatible array element types for parameter %q", name)
			}
			if p.IsArray != original.IsArray {
				return fmt.Errorf("parameter %q cannot be bound as both scalar and array", p.Name)
			}
			rewrite[name] = original
		} else {
			// An additional rewrite input cannot supply its own assumptions.
			p.Nullable = true
			p.BitWidth = 0
			if p.Type == schema.TypeUnknown {
				p.Type = schema.TypeInt
			}
		}
	}
	applyParams(q1, source)
	applyParams(q2, rewrite)
	return nil
}
