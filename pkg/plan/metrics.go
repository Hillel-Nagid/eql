package plan

import (
	"encoding/json"
	"fmt"
	"math"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// Metrics deliberately excludes raw plans, which can contain bound values.
// A missing estimate or measurement is not the same as zero.
type Metrics struct {
	Cost          *float64 `json:"cost,omitempty"`
	EstimatedRows *float64 `json:"estimated_rows,omitempty"`
	ExecutionMS   *float64 `json:"execution_ms,omitempty"`
	ActualRows    *float64 `json:"actual_rows,omitempty"`
	Buffers       *Buffers `json:"buffers,omitempty"`
	Operators     []string `json:"operators,omitempty"`
	Indexes       []string `json:"indexes,omitempty"`
	FullScans     []string `json:"full_scans,omitempty"`
	Sorts         int      `json:"sorts"`
	TempTables    int      `json:"temp_tables"`
}

type Buffers struct {
	SharedHit   int64 `json:"shared_hit"`
	SharedRead  int64 `json:"shared_read"`
	TempRead    int64 `json:"temp_read"`
	TempWritten int64 `json:"temp_written"`
}

type pgNode struct {
	NodeType  string   `json:"Node Type"`
	Relation  string   `json:"Relation Name"`
	Index     string   `json:"Index Name"`
	Cost      *float64 `json:"Total Cost"`
	Rows      *float64 `json:"Plan Rows"`
	Actual    *float64 `json:"Actual Rows"`
	Hits      int64    `json:"Shared Hit Blocks"`
	Reads     int64    `json:"Shared Read Blocks"`
	TempRead  int64    `json:"Temp Read Blocks"`
	TempWrite int64    `json:"Temp Written Blocks"`
	Plans     []pgNode `json:"Plans"`
}

func (n pgNode) collect(m *Metrics) {
	m.Operators = append(m.Operators, n.NodeType)
	if n.Index != "" {
		m.Indexes = append(m.Indexes, n.Index)
	}
	switch n.NodeType {
	case "Seq Scan":
		m.FullScans = append(m.FullScans, n.Relation)
	case "Sort", "Incremental Sort":
		m.Sorts++
	}
	for _, child := range n.Plans {
		child.collect(m)
	}
}

func postgresPlan(raw []byte, analyze bool) (Metrics, error) {
	var plans []struct {
		Plan pgNode   `json:"Plan"`
		MS   *float64 `json:"Execution Time"`
	}
	if json.Unmarshal(raw, &plans) != nil || len(plans) != 1 {
		return Metrics{}, fmt.Errorf("invalid PostgreSQL JSON plan")
	}
	n := plans[0].Plan
	if n.NodeType == "" || n.Cost == nil || n.Rows == nil || *n.Cost < 0 || *n.Rows < 0 {
		return Metrics{}, fmt.Errorf("missing or invalid PostgreSQL root estimates")
	}
	m := Metrics{Cost: n.Cost, EstimatedRows: n.Rows}
	n.collect(&m)
	if analyze {
		if plans[0].MS == nil || *plans[0].MS < 0 || n.Actual == nil {
			return Metrics{}, fmt.Errorf("missing PostgreSQL ANALYZE metrics")
		}
		m.ExecutionMS, m.ActualRows = plans[0].MS, n.Actual
		// Parent buffer counts are inclusive; summing children double counts.
		m.Buffers = &Buffers{n.Hits, n.Reads, n.TempRead, n.TempWrite}
	}
	return m, nil
}

// MySQL JSON format v1 uses string costs, optional row estimates and
// heterogeneous nested objects (ordering_operation, nested_loop, etc.).
func mysqlPlan(raw []byte) (Metrics, error) {
	var plan struct {
		Block map[string]any `json:"query_block"`
	}
	if json.Unmarshal(raw, &plan) != nil || len(plan.Block) == 0 {
		return Metrics{}, fmt.Errorf("invalid MySQL JSON plan")
	}
	var m Metrics
	if info, ok := plan.Block["cost_info"].(map[string]any); ok {
		if value, ok := info["query_cost"]; ok {
			cost, err := strconv.ParseFloat(fmt.Sprint(value), 64)
			if err != nil || cost < 0 || math.IsNaN(cost) || math.IsInf(cost, 0) {
				return Metrics{}, fmt.Errorf("invalid MySQL query_cost")
			}
			m.Cost = &cost
		}
	}
	collectMySQL(plan.Block, &m, true)
	return m, nil
}

func collectMySQL(value any, m *Metrics, outer bool) {
	switch v := value.(type) {
	case []any:
		for _, child := range v {
			collectMySQL(child, m, outer)
		}
	case map[string]any:
		if v["using_filesort"] == true {
			m.Sorts++
			m.Operators = append(m.Operators, "filesort")
		}
		if v["using_temporary_table"] == true {
			m.TempTables++
			m.Operators = append(m.Operators, "temporary_table")
		}
		if table, ok := v["table_name"].(string); ok {
			access, _ := v["access_type"].(string)
			if access != "" {
				m.Operators = append(m.Operators, access)
			}
			if access == "ALL" {
				m.FullScans = append(m.FullScans, table)
			}
			if key, ok := v["key"].(string); ok {
				m.Indexes = append(m.Indexes, table+"."+key)
			}
			// The last outer table reports estimated join output, not the
			// number of rows returned after LIMIT or aggregation.
			if rows, ok := v["rows_produced_per_join"].(float64); ok && outer {
				m.EstimatedRows = &rows
			}
		}
		keys := make([]string, 0, len(v))
		for k := range v {
			keys = append(keys, k)
		}
		slices.Sort(keys)
		for _, k := range keys {
			collectMySQL(v[k], m, outer && !strings.Contains(k, "subquer") && k != "query_specifications")
		}
	}
}

// EXPLAIN ANALYZE on 8.0 emits TREE text, not JSON. Read the root iterator
// only: child timings are inclusive and reported per loop.
var mysqlActual = regexp.MustCompile(`\(actual time=[0-9.eE+-]+\.\.([0-9.eE+-]+) rows=([0-9.eE+-]+) loops=1\)\s*$`)

func (m *Metrics) mysqlAnalyze(tree string) error {
	line, _, _ := strings.Cut(strings.TrimSpace(tree), "\n")
	match := mysqlActual.FindStringSubmatch(line)
	if match == nil {
		return fmt.Errorf("missing MySQL root iterator timing")
	}
	ms, err := strconv.ParseFloat(match[1], 64)
	rows, rowsErr := strconv.ParseFloat(match[2], 64)
	if err != nil || rowsErr != nil || ms < 0 || rows < 0 {
		return fmt.Errorf("invalid MySQL root iterator metrics")
	}
	m.ExecutionMS, m.ActualRows = &ms, &rows
	return nil
}
