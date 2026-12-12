package smt

import (
	"encoding/json"
	"fmt"
	"sort"
	"strings"
	"time"

	"eql/pkg/schema"
)

// CounterexampleTable holds the minimal concrete rows for one base table.
type CounterexampleTable struct {
	Table   string   `json:"table"`
	Columns []string `json:"columns"`
	Rows    [][]any  `json:"rows"` // nil represents SQL NULL
}

// QueryOutput holds the concrete rows returned by Q1 or Q2 on the counterexample DB.
type QueryOutput struct {
	Columns []string `json:"columns"`
	Rows    [][]any  `json:"rows"`
}

// Counterexample is a minimal concrete database instance refuting equivalence of Q1 and Q2.
type Counterexample struct {
	Bound        int                   `json:"bound"`
	Semantics    string                `json:"semantics"` // "bag" or "list"
	Tables       []CounterexampleTable `json:"tables"`
	Params       map[string]any        `json:"params,omitempty"` // decoded symbolic query parameter values
	Q1Result     QueryOutput           `json:"q1_result"`
	Q2Result     QueryOutput           `json:"q2_result"`
	Q1Overflow   bool                  `json:"q1_overflow,omitempty"`
	Q2Overflow   bool                  `json:"q2_overflow,omitempty"`
	Q1Error      string                `json:"q1_error,omitempty"`
	Q2Error      string                `json:"q2_error,omitempty"`
	DiffSummary  string                `json:"diff_summary"`
	LiveVerified bool                  `json:"live_verified,omitempty"`
	LiveStatus   string                `json:"live_status,omitempty"` // "confirmed", "spurious_filtered", "skipped"
	Minimized    bool                  `json:"minimized,omitempty"`
}

func (e *encoder) decodeCounterexample(vals map[string]ModelVal, r1, r2 *SymRel) *Counterexample {
	ce := &Counterexample{
		Bound:     e.req.Bound,
		Semantics: "bag",
	}
	if e.req.UseListSemantics {
		ce.Semantics = "list"
	}

	// Decode base tables (active rows only — may be 0 rows!).
	for _, tblName := range e.tableOrder {
		rel := e.baseTables[tblName]
		cols := make([]string, len(rel.Attrs))
		for i, a := range rel.Attrs {
			cols[i] = a.Name
		}
		rows := make([][]any, 0)
		for _, r := range rel.Rows {
			if vals[r.Del.Raw].BoolVal {
				continue
			}
			row := make([]any, len(r.Cols))
			for c, col := range r.Cols {
				isNull := !isConstTerm(col.IsNull) && vals[col.IsNull.Raw].BoolVal
				if col.IsNull.Raw == "true" {
					isNull = true
				}
				if isNull {
					row[c] = nil
				} else {
					row[c] = e.decodeScalar(vals[col.Val.Raw], col.Type)
				}
			}
			rows = append(rows, row)
		}
		ce.Tables = append(ce.Tables, CounterexampleTable{
			Table:   tblName,
			Columns: cols,
			Rows:    rows,
		})
	}

	if len(e.paramOrder) > 0 || len(e.arrayOrder) > 0 {
		ce.Params = make(map[string]any, len(e.paramOrder)+len(e.arrayOrder))
		for _, pname := range e.paramOrder {
			pv := e.params[pname]
			isNull := !isConstTerm(pv.IsNull) && vals[pv.IsNull.Raw].BoolVal
			if pv.IsNull.Raw == "true" {
				isNull = true
			}
			if isNull {
				ce.Params[pname] = nil
			} else {
				ce.Params[pname] = e.decodeScalar(vals[pv.Val.Raw], pv.Type)
			}
		}
		for _, aname := range e.arrayOrder {
			arr := e.arrays[aname]
			isNull := !isConstTerm(arr.IsNull) && vals[arr.IsNull.Raw].BoolVal
			if arr.IsNull.Raw == "true" {
				isNull = true
			}
			if isNull {
				ce.Params[aname] = nil
				continue
			}
			items := make([]any, 0, len(arr.Elems))
			for _, el := range arr.Elems {
				if vals[el.Del.Raw].BoolVal {
					continue
				}
				elNull := !isConstTerm(el.Cols[0].IsNull) && vals[el.Cols[0].IsNull.Raw].BoolVal
				if elNull {
					items = append(items, nil)
				} else {
					items = append(items, e.decodeScalar(vals[el.Cols[0].Val.Raw], arr.ElemType))
				}
			}
			ce.Params[aname] = items
		}
	}

	ce.Q1Result = e.decodeQueryOutput(vals, r1, e.q1OutSym)
	ce.Q2Result = e.decodeQueryOutput(vals, r2, e.q2OutSym)
	decodeError := func(name string, output *QueryOutput) (string, bool) {
		code := vals[name].IntVal
		if code != 0 {
			output.Rows = nil
		}
		switch code {
		case errOverflow:
			return "numeric overflow", true
		case errDivisionByZero:
			return "division by zero", false
		case errCardinality:
			return "scalar subquery returned multiple rows", false
		}
		return "", false
	}
	ce.Q1Error, ce.Q1Overflow = decodeError(e.q1ErrVar, &ce.Q1Result)
	ce.Q2Error, ce.Q2Overflow = decodeError(e.q2ErrVar, &ce.Q2Result)
	if ce.Q1Error != ce.Q2Error {
		ce.DiffSummary = fmt.Sprintf("runtime error mismatch: q1=%s, q2=%s", resultStatus(ce.Q1Error), resultStatus(ce.Q2Error))
	} else {
		ce.DiffSummary = summarizeDiff(ce.Q1Result.Rows, ce.Q2Result.Rows, e.req.UseListSemantics)
	}
	return ce
}

func resultStatus(err string) string {
	if err == "" {
		return "success"
	}
	return err
}

func (e *encoder) decodeQueryOutput(vals map[string]ModelVal, rel *SymRel, bound []boundRow) QueryOutput {
	cols := make([]string, len(rel.Attrs))
	for i, a := range rel.Attrs {
		cols[i] = a.Name
	}
	rows := make([][]any, 0)
	for _, br := range bound {
		if vals[br.delVar].BoolVal {
			continue
		}
		row := make([]any, len(br.valVar))
		for c := range br.valVar {
			if vals[br.nullVar[c]].BoolVal {
				row[c] = nil
			} else {
				row[c] = e.decodeScalar(vals[br.valVar[c]], br.types[c])
			}
		}
		rows = append(rows, row)
	}
	return QueryOutput{Columns: cols, Rows: rows}
}

func (e *encoder) decodeScalar(mv ModelVal, tp schema.DataType) any {
	switch tp {
	case schema.TypeBool:
		return mv.BoolVal
	case schema.TypeFloat, schema.TypeInt:
		if mv.exact == nil {
			return nil
		}
		if mv.exact.IsInt() && mv.exact.Num().IsInt64() {
			return mv.IntVal
		}
		if digits, exact := mv.exact.FloatPrec(); exact {
			return json.Number(mv.exact.FloatString(digits))
		}
		// A non-terminating rational cannot be represented by a JSON number.
		return mv.exact.RatString()
	case schema.TypeString:
		if s, ok := e.idToStr[mv.IntVal]; ok {
			return s
		}
		return fmt.Sprintf("s_%d", mv.IntVal)
	case schema.TypeDate:
		if s, ok := e.idToDate[mv.IntVal]; ok {
			return s
		}
		// Days since 1970-01-01 (strictly monotonic with SMT Int ordering).
		return time.Unix(mv.IntVal*86400, 0).UTC().Format("2006-01-02")
	case schema.TypeTimestamp:
		if s, ok := e.idToTimestamp[mv.IntVal]; ok {
			return s
		}
		// Microseconds since 1970-01-01 00:00:00 UTC (strictly monotonic with SMT Int ordering).
		t := time.UnixMicro(mv.IntVal).UTC()
		if t.Nanosecond() != 0 {
			return t.Format("2006-01-02 15:04:05.000000")
		}
		return t.Format("2006-01-02 15:04:05")
	default:
		return mv.IntVal
	}
}

func summarizeDiff(r1, r2 [][]any, listMode bool) string {
	if len(r1) != len(r2) {
		return fmt.Sprintf("row count differs: q1 returns %d row(s), q2 returns %d row(s)", len(r1), len(r2))
	}
	if listMode {
		for i := range r1 {
			if !slicesEqualAny(r1[i], r2[i]) {
				return fmt.Sprintf("row %d differs (list semantics): q1=%s vs q2=%s", i, formatRow(r1[i]), formatRow(r2[i]))
			}
		}
		return "outputs differ under list semantics"
	}

	// Bag diff: compare multiplicities.
	m1 := make(map[string]int)
	m2 := make(map[string]int)
	for _, r := range r1 {
		m1[formatRow(r)]++
	}
	for _, r := range r2 {
		m2[formatRow(r)]++
	}
	var keys []string
	seen := make(map[string]bool)
	for k := range m1 {
		seen[k] = true
		keys = append(keys, k)
	}
	for k := range m2 {
		if !seen[k] {
			keys = append(keys, k)
		}
	}
	sort.Strings(keys)
	for _, k := range keys {
		c1, c2 := m1[k], m2[k]
		if c1 != c2 {
			if c1 > 0 && c2 == 0 {
				return fmt.Sprintf("q1 produces row %s (x%d) not returned by q2", k, c1)
			}
			if c2 > 0 && c1 == 0 {
				return fmt.Sprintf("q2 produces row %s (x%d) not returned by q1", k, c2)
			}
			return fmt.Sprintf("row multiplicity differs for %s: q1 has %d, q2 has %d", k, c1, c2)
		}
	}
	return "outputs differ under bag semantics"
}

func formatRow(r []any) string {
	parts := make([]string, len(r))
	for i, v := range r {
		if v == nil {
			parts[i] = "NULL"
		} else if s, ok := v.(string); ok {
			parts[i] = fmt.Sprintf("%q", s)
		} else {
			parts[i] = fmt.Sprintf("%v", v)
		}
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
