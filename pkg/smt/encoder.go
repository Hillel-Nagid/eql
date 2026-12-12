package smt

import (
	"context"
	"fmt"
	"math"
	"slices"
	"sort"
	"strings"
	"time"

	"eql/pkg/dialect"
	"eql/pkg/ir"
	"eql/pkg/schema"
)

// SymVal is a symbolic SQL value with 3-valued NULL tracking and optional numeric/collation metadata.
type SymVal struct {
	IsNull          Term
	Val             Term
	Type            schema.DataType
	BitWidth        int
	Unsigned        bool
	Precision       int
	Scale           int
	HasFixedScale   bool
	ScaledInt       Term   // underlying exact integer when HasFixedScale is true (val * 10^Scale == to_real(ScaledInt))
	Collation       string // optional column collation
	CaseSensitive   bool   // effective case sensitivity for TypeString
	ExplicitCase    bool   // true when CaseSensitive comes from a schema column/collation rather than a bare literal
	ExplicitCollate bool   // expression-level COLLATE takes precedence over column defaults
	json            *jsonShape
}

// SymArray models a bounded symbolic SQL array parameter (e.g. $1::uuid[] or sqlc.slice).
type SymArray struct {
	Name     string
	IsNull   Term
	ElemType schema.DataType
	Elems    []SymTuple // each tuple has 1 column + Del flag
}

// SymTuple is a symbolic SQL tuple with a VeriEQL DEL(t) deletion flag.
type SymTuple struct {
	Del  Term
	Cols []SymVal
	why  *lineage

	// Temporary expression scope, only set on copies used during evaluation.
	group     *groupScope
	windows   map[*ir.WindowExpr][]SymVal
	windowIdx int
}

type groupScope struct {
	rows   []SymTuple
	member []Term
	active Term
}

// SymRel is a bounded symbolic relation.
type SymRel struct {
	Attrs []ir.Attr
	Rows  []SymTuple
}

// VerifyRequest holds the inputs to one bounded VeriEQL SMT check at bound N.
type VerifyRequest struct {
	Dialect          dialect.Dialect
	Schema           *schema.Schema
	Q1               ir.Query
	Q2               ir.Query
	Bound            int
	TableBounds      map[string]int // case-insensitive per-table caps, including zero
	MaxEncodingCost  int64          // zero uses DefaultMaxEncodingCost
	UseListSemantics bool
	StrictNumeric    bool
	CheckOverflow    bool
	ExcludedModels   []ExcludedDB
	Timeout          time.Duration
	Parameters       *ParameterDomain
	ArrayBound       int
}

// VerifyOutcome is the result of running VeriEQL at a single bound N.
type VerifyOutcome struct {
	Bound          int
	Status         Status
	Counterexample *Counterexample
	Elapsed        time.Duration
	ErrMsg         string
	EncodingCost   int64
	ProofScope     *ProofScope
}

// Engine executes VeriEQL bounded equivalence verification using Z3.
type Engine struct {
	Solver   *Solver
	sessions map[int]*session
}

func NewEngine(z3Binary string) *Engine {
	return &Engine{Solver: NewSolver(z3Binary)}
}

// VerifyAtBound encodes (Q1, Q2, Schema, ICs) at cardinality bound 0..N and invokes Z3.
func (eng *Engine) VerifyAtBound(ctx context.Context, req VerifyRequest) VerifyOutcome {
	plan, err := planEncoding(req)
	if err != nil {
		return VerifyOutcome{Bound: req.Bound, Status: StatusError, ErrMsg: err.Error()}
	}
	return eng.solveScoped(ctx, plan)
}

func (eng *Engine) solvePlan(ctx context.Context, plan encodingPlan) VerifyOutcome {
	req := plan.req
	budget := req.MaxEncodingCost
	if budget == 0 {
		budget = DefaultMaxEncodingCost
	}
	if plan.cost > budget || plan.cost == math.MaxInt64 {
		return VerifyOutcome{Bound: req.Bound, Status: StatusUnknown, EncodingCost: plan.cost,
			ErrMsg: fmt.Sprintf("estimated encoding cost %d exceeds budget %d; reduce the bound or set table bounds", plan.cost, budget)}
	}
	if err := ctx.Err(); err != nil {
		return VerifyOutcome{Bound: req.Bound, Status: StatusTimeout, ErrMsg: err.Error(), EncodingCost: plan.cost}
	}
	enc := newEncoder(req)
	enc.keyJoins = plan.keyJoins
	r1, r2, err := enc.encodeAll()
	if err != nil {
		return VerifyOutcome{
			Bound:        req.Bound,
			Status:       StatusError,
			ErrMsg:       err.Error(),
			EncodingCost: plan.cost,
		}
	}

	if plan.proofOnly {
		// A locally comparable coercion (e.g. date to timestamp) is not
		// necessarily interchangeable in the parent's expression.
		attrs := req.Q1.OutputAttrs()
		for _, rel := range []*SymRel{r1, r2} {
			if !slices.Equal(rel.Attrs, attrs) {
				return VerifyOutcome{Status: StatusUnknown}
			}
			for _, row := range rel.Rows {
				for i, col := range row.Cols {
					if col.Type != attrs[i].Type || col.Val.Sort != dataTypeToSort(col.Type) {
						return VerifyOutcome{Status: StatusUnknown}
					}
				}
			}
		}
		res := eng.solve(ctx, enc.sc, nil, req.Bound, req.Timeout)
		return VerifyOutcome{Bound: req.Bound, Status: res.Status, Elapsed: res.Elapsed, EncodingCost: plan.cost}
	}

	// Collect all symbolic variables we need from Z3 if `sat` (counterexample).
	var evalVars []string
	for _, tblName := range enc.tableOrder {
		rel := enc.baseTables[tblName]
		for _, row := range rel.Rows {
			evalVars = append(evalVars, row.Del.Raw)
			for _, col := range row.Cols {
				if !isConstTerm(col.IsNull) {
					evalVars = append(evalVars, col.IsNull.Raw)
				}
				if !isConstTerm(col.Val) {
					evalVars = append(evalVars, col.Val.Raw)
				}
			}
		}
	}
	evalVars = append(evalVars, enc.parameterVars()...)
	enc.q1OutSym = enc.bindOutputVars("q1", r1.Rows, &evalVars)
	enc.q2OutSym = enc.bindOutputVars("q2", r2.Rows, &evalVars)
	for i := range enc.collections {
		list := &enc.collections[i]
		list.bound = enc.bindOutputVars(fmt.Sprintf("seq%d", i), list.rows, &evalVars)
	}
	if enc.tieVar != "" {
		evalVars = append(evalVars, enc.tieVar)
	}
	if enc.q1ErrVar != "" {
		evalVars = append(evalVars, enc.q1ErrVar)
	}
	if enc.q2ErrVar != "" {
		evalVars = append(evalVars, enc.q2ErrVar)
	}
	if enc.rewriteLimitErrorVar != "" {
		evalVars = append(evalVars, enc.rewriteLimitErrorVar)
	}
	evalVars = append(evalVars, enc.trace.vars...)

	res := eng.solve(ctx, enc.sc, evalVars, req.Bound, req.Timeout)
	if res.Status == StatusSat && enc.tieVar != "" && res.Values[enc.tieVar].BoolVal {
		// An ordering tie with unequal payloads is not a counterexample.
		// Try to find a deterministic witness before returning inconclusive.
		enc.sc.Assert(Not(Var(enc.tieVar, SortBool)))
		remaining := req.Timeout
		if remaining > 0 {
			remaining -= res.Elapsed
			if remaining <= 0 {
				return VerifyOutcome{Bound: req.Bound, Status: StatusTimeout, Elapsed: res.Elapsed}
			}
		}
		again := eng.solve(ctx, enc.sc, evalVars, req.Bound, remaining)
		again.Elapsed += res.Elapsed
		res = again
		if res.Status == StatusUnsat {
			res.Status = StatusUnknown
			res.ErrMsg = "aggregate ORDER BY can tie on different values; add a unique tie-breaker"
		}
	}

	out := VerifyOutcome{
		Bound:        req.Bound,
		Status:       res.Status,
		Elapsed:      res.Elapsed,
		ErrMsg:       res.ErrMsg,
		EncodingCost: plan.cost,
	}
	if res.Status == StatusSat {
		out.Counterexample = enc.decodeCounterexample(res.Values, r1, r2)
	}
	return out
}

type encoder struct {
	req        VerifyRequest
	sc         *Script
	keyJoins   map[*ir.Join]bool
	baseTables map[string]*SymRel
	tableOrder []string
	cteEnv     map[string]*SymRel
	outerRows  []SymTuple
	subqueries map[ir.Query]*subqueryMemo
	trace      provenance

	curQuery             int
	active               Term // execution guard including outer rows and conditional branches
	errors               [2]Term
	q1ErrVar             string
	q2ErrVar             string
	rewriteLimitErrors   []Term
	rewriteLimitErrorVar string
	parameterPredicate   bool

	// String IDs are identities, not order keys.
	strToID       map[string]int64
	idToStr       map[int64]string
	stringKeys    map[string]stringCollation
	usedTextBytes bool
	nextStr       int64

	dateToID      map[string]int64
	idToDate      map[int64]string
	tsToID        map[string]int64
	idToTimestamp map[int64]string
	literalErr    error

	// Universally quantified symbolic scalar parameters ($1, ?, sqlc.arg/narg) & arrays.
	params     map[string]SymVal
	paramOrder []string
	arrays     map[string]*SymArray
	arrayOrder []string

	collections []orderedCollection
	ties        []Term
	tieVar      string

	q1OutSym []boundRow
	q2OutSym []boundRow
}

type boundRow struct {
	delVar  string
	nullVar []string
	valVar  []string
	types   []schema.DataType
}

func newEncoder(req VerifyRequest) *encoder {
	return &encoder{
		req:           req,
		active:        True,
		errors:        [2]Term{Zero, Zero},
		sc:            NewScript(),
		baseTables:    make(map[string]*SymRel),
		cteEnv:        make(map[string]*SymRel),
		subqueries:    make(map[ir.Query]*subqueryMemo),
		strToID:       make(map[string]int64),
		idToStr:       make(map[int64]string),
		stringKeys:    make(map[string]stringCollation),
		nextStr:       1,
		dateToID:      make(map[string]int64),
		idToDate:      make(map[int64]string),
		tsToID:        make(map[string]int64),
		idToTimestamp: make(map[int64]string),
		params:        make(map[string]SymVal),
		arrays:        make(map[string]*SymArray),
	}
}

func (e *encoder) internString(s string) int64 {
	if id, ok := e.strToID[s]; ok {
		return id
	}
	id := e.nextStr
	e.nextStr++
	e.strToID[s] = id
	e.idToStr[id] = s
	return id
}

func (e *encoder) internDate(s string) int64 {
	if id, ok := e.dateToID[s]; ok {
		return id
	}
	// Parse YYYY-MM-DD (or date prefix) into days since 1970-01-01 so `<` and `>` on dates are exact.
	if t, ok := parseSQLDateOrTimestamp(s); ok {
		days := t.UTC().Truncate(24*time.Hour).Unix() / 86400
		e.dateToID[s] = days
		e.idToDate[days] = t.UTC().Format("2006-01-02")
		return days
	}
	e.literalErr = fmt.Errorf("unsupported date literal %q", s)
	return 0
}

func (e *encoder) internTimestamp(s string) int64 {
	if id, ok := e.tsToID[s]; ok {
		return id
	}
	// Parse full SQL timestamp/datetime into exact UTC microseconds since epoch so range queries are order-faithful.
	if t, ok := parseSQLDateOrTimestamp(s); ok {
		us := t.UTC().UnixMicro()
		e.tsToID[s] = us
		e.idToTimestamp[us] = s
		return us
	}
	e.literalErr = fmt.Errorf("unsupported timestamp literal %q", s)
	return 0
}

func parseSQLDateOrTimestamp(s string) (time.Time, bool) {
	trimmed := strings.TrimSpace(s)
	layouts := []string{
		time.RFC3339Nano,
		time.RFC3339,
		"2006-01-02 15:04:05.999999999Z07:00",
		"2006-01-02 15:04:05.999999999-07",
		"2006-01-02 15:04:05.999999",
		"2006-01-02 15:04:05",
		"2006-01-02T15:04:05.999999",
		"2006-01-02T15:04:05",
		"2006-01-02",
	}
	for _, layout := range layouts {
		if t, err := time.Parse(layout, trimmed); err == nil && t.Nanosecond()%1000 == 0 {
			return t, true
		}
	}
	return time.Time{}, false
}

func (e *encoder) encodeAll() (*SymRel, *SymRel, error) {
	if err := e.encodeParameters(); err != nil {
		return nil, nil, err
	}
	// 1. Discover referenced base tables (+ transitive FK target tables).
	needed := e.collectNeededTables()
	e.tableOrder = needed

	// 2. Create symbolic base tables with true 0..N bounded cardinality + symmetry breaking.
	for _, tblName := range e.tableOrder {
		tbl, ok := e.req.Schema.TableByName(tblName)
		if !ok {
			return nil, nil, fmt.Errorf("missing table %q in schema", tblName)
		}
		e.createBaseTable(tbl)
	}

	// 3. Encode integrity constraints (PK, UNIQUE, FK, CHECK, AUTO_INCREMENT).
	if err := e.encodeIntegrityConstraints(); err != nil {
		return nil, nil, err
	}

	// 4. Symbolically execute Q1 and Q2.
	e.curQuery = 1
	r1, err := e.evalQuery(e.req.Q1)
	if err != nil {
		return nil, nil, fmt.Errorf("encode q1: %w", err)
	}
	e.curQuery = 2
	r2, err := e.evalQuery(e.req.Q2)
	if err != nil {
		return nil, nil, fmt.Errorf("encode q2: %w", err)
	}
	e.curQuery = 0
	// Parameters are discovered lazily while evaluating both queries.
	if err := e.encodeExcludedModels(); err != nil {
		return nil, nil, err
	}
	if e.literalErr != nil {
		return nil, nil, e.literalErr
	}

	// 5. Assert non-equivalence: NOT equiv(r1, r2) so SAT = counterexample, UNSAT = equivalent up to bound N.
	var eqFormula Term
	if e.req.UseListSemantics {
		eqFormula = e.encodeListEquivalence(r1, r2)
	} else {
		eqFormula = e.encodeBagEquivalence(r1, r2)
	}
	if e.errors[0] != Zero || e.errors[1] != Zero {
		q1Err := e.sc.DeclareConst("out_q1_error", SortInt)
		q2Err := e.sc.DeclareConst("out_q2_error", SortInt)
		e.sc.Assert(Eq(q1Err, e.errors[0]))
		e.sc.Assert(Eq(q2Err, e.errors[1]))
		e.q1ErrVar = q1Err.Raw
		e.q2ErrVar = q2Err.Raw
		eqFormula = And(
			Eq(q1Err, q2Err),
			Implies(Eq(q1Err, Zero), eqFormula),
		)
	}
	if len(e.rewriteLimitErrors) > 0 {
		invalid := e.sc.DeclareConst("out_q2_invalid_limit", SortBool)
		e.sc.Assert(Eq(invalid, Or(e.rewriteLimitErrors...)))
		e.rewriteLimitErrorVar = invalid.Raw
		eqFormula = And(Not(invalid), eqFormula)
	}
	if len(e.ties) > 0 {
		tie := e.sc.DeclareConst("ambiguous_aggregate_order", SortBool)
		e.sc.Assert(Eq(tie, Or(e.ties...)))
		e.tieVar = tie.Raw
		e.sc.Assert(Or(tie, Not(eqFormula)))
	} else {
		e.sc.Assert(Not(eqFormula))
	}
	e.emitStringAxioms()

	return r1, r2, nil
}

func (e *encoder) collectNeededTables() []string {
	seen := make(map[string]bool)
	var walk func(q ir.Query)
	var walkExpr func(ex ir.Expr)

	walkExpr = func(ex ir.Expr) {
		if ex == nil {
			return
		}
		switch n := ex.(type) {
		case *ir.UnaryExpr:
			walkExpr(n.Arg)
		case *ir.BinaryExpr:
			walkExpr(n.Left)
			walkExpr(n.Right)
		case *ir.CaseExpr:
			for _, w := range n.Whens {
				walkExpr(w.Cond)
				walkExpr(w.Result)
			}
			walkExpr(n.Else)
		case *ir.CoalesceExpr:
			for _, a := range n.Args {
				walkExpr(a)
			}
		case *ir.NullIfExpr:
			walkExpr(n.Left)
			walkExpr(n.Right)
		case *ir.CastExpr:
			walkExpr(n.Arg)
		case *ir.RoundExpr:
			walkExpr(n.Arg)
		case *ir.WindowExpr:
			walkExpr(n.Arg)
			walkExpr(n.Default)
			for _, p := range n.PartitionBy {
				walkExpr(p)
			}
			for _, o := range n.OrderBy {
				walkExpr(o.Expr)
			}
		case *ir.InListExpr:
			walkExpr(n.Expr)
			for _, it := range n.List {
				walkExpr(it)
			}
		case *ir.InSubqueryExpr:
			for _, ex := range n.Exprs {
				walkExpr(ex)
			}
			walk(n.Subquery)
		case *ir.ExistsExpr:
			walk(n.Subquery)
		case *ir.ScalarSubqueryExpr:
			walk(n.Subquery)
		case *ir.AggExpr:
			walkExpr(n.Arg)
			walkExpr(n.Filter)
			for _, k := range n.OrderBy {
				walkExpr(k.Expr)
			}
		case *ir.FuncExpr:
			for _, a := range n.Args {
				walkExpr(a)
			}
		case *ir.ArrayAnyExpr:
			walkExpr(n.Elem)
		}
	}

	walk = func(q ir.Query) {
		if q == nil {
			return
		}
		switch n := q.(type) {
		case *ir.ArrayScan:
			n.WalkInputs(walkExpr)
		case *ir.Scan:
			if _, ok := e.req.Schema.TableByName(n.Table); ok {
				seen[strings.ToLower(n.Table)] = true
			}
		case *ir.Values:
			for _, row := range n.Rows {
				for _, ex := range row {
					walkExpr(ex)
				}
			}
		case *ir.Filter:
			walk(n.Input)
			walkExpr(n.Pred)
		case *ir.Project:
			walk(n.Input)
			for _, it := range n.Items {
				walkExpr(it.Expr)
			}
		case *ir.Rename:
			walk(n.Input)
		case *ir.Join:
			walk(n.Left)
			walk(n.Right)
			walkExpr(n.On)
		case *ir.Aggregate:
			walk(n.Input)
			for _, g := range n.GroupBy {
				walkExpr(g)
			}
			walkExpr(n.Having)
			for _, it := range n.Items {
				walkExpr(it.Expr)
			}
		case *ir.SetOp:
			walk(n.Left)
			walk(n.Right)
		case *ir.With:
			for _, c := range n.CTEs {
				walk(c.Query)
			}
			walk(n.Main)
		case *ir.Sort:
			walk(n.Input)
			for _, k := range n.Keys {
				walkExpr(k.Expr)
			}
		case *ir.Limit:
			walk(n.Input)
			walkExpr(n.CountExpr)
			walkExpr(n.OffsetExpr)
		}
	}

	walk(e.req.Q1)
	walk(e.req.Q2)

	// Transitively include FK target tables so FK constraints can be enforced.
	changed := true
	for changed {
		changed = false
		for _, c := range e.req.Schema.Constraints {
			if c.Kind == schema.ConstraintForeignKey && seen[strings.ToLower(c.Table)] && !seen[strings.ToLower(c.RefTable)] {
				if _, ok := e.req.Schema.TableByName(c.RefTable); ok {
					seen[strings.ToLower(c.RefTable)] = true
					changed = true
				}
			}
		}
	}

	out := make([]string, 0, len(seen))
	for name := range seen {
		out = append(out, name)
	}
	sort.Strings(out)
	return out
}

func (e *encoder) createBaseTable(tbl *schema.Table) {
	attrs := make([]ir.Attr, len(tbl.Columns))
	for i, c := range tbl.Columns {
		attrs[i] = ir.Attr{
			Table:     tbl.Name,
			Name:      c.Name,
			Type:      c.Type,
			Nullable:  c.Nullable,
			BitWidth:  c.BitWidth,
			Unsigned:  c.Unsigned,
			Precision: c.Precision,
			Scale:     c.Scale,
			Collation: c.Collation,
		}
	}

	rows := make([]SymTuple, e.req.tableBound(tbl.Name))
	for i := range rows {
		del := e.sc.DeclareConst(fmt.Sprintf("del_%s_%d", sanitizeSMT(tbl.Name), i), SortBool)
		cols := make([]SymVal, len(tbl.Columns))
		for j, c := range tbl.Columns {
			var isNull Term
			if !c.Nullable {
				isNull = False
			} else {
				isNull = e.sc.DeclareConst(fmt.Sprintf("null_%s_%d_%s", sanitizeSMT(tbl.Name), i, sanitizeSMT(c.Name)), SortBool)
			}
			valSort := dataTypeToSort(c.Type)
			val := e.sc.DeclareConst(fmt.Sprintf("val_%s_%d_%s", sanitizeSMT(tbl.Name), i, sanitizeSMT(c.Name)), valSort)
			cols[j] = SymVal{
				IsNull:        isNull,
				Val:           val,
				Type:          c.Type,
				BitWidth:      c.BitWidth,
				Unsigned:      c.Unsigned,
				Precision:     c.Precision,
				Scale:         c.Scale,
				Collation:     c.Collation,
				CaseSensitive: c.IsCaseSensitive(e.req.Dialect),
				ExplicitCase:  c.Type == schema.TypeString,
			}
			if strings.EqualFold(c.RawType, "jsonb") || strings.EqualFold(c.RawType, "json") {
				cols[j].json = &jsonShape{}
			}

			// Canonicalize deleted rows and NULL values to eliminate redundant Z3 search states.
			zeroVal := defaultZeroForSort(valSort)
			e.sc.Assert(Implies(del, And(Not(isNull), Eq(val, zeroVal))))
			if c.Nullable {
				e.sc.Assert(Implies(isNull, Eq(val, zeroVal)))
			}
			e.applyNumericBounds(del, &cols[j])
			e.applyTemporalColumnBounds(c, del, isNull, val)
		}
		rows[i] = SymTuple{Del: del, Cols: cols, why: &lineage{source: RowRef{Table: strings.ToLower(tbl.Name), Row: i}}}

		// Symmetry breaking for 0..N cardinality: active rows always form a prefix [0..k-1].
		if i > 0 {
			e.sc.Assert(Implies(rows[i-1].Del, rows[i].Del))
		}
	}

	e.baseTables[strings.ToLower(tbl.Name)] = &SymRel{Attrs: attrs, Rows: rows}
}

func (e *encoder) applyTemporalColumnBounds(c schema.Column, del, isNull, val Term) {
	if c.Type == schema.TypeDate || c.Type == schema.TypeTimestamp {
		e.sc.Assert(Implies(And(Not(del), Not(isNull)), e.temporalInRange(c, val)))
	}
}

func (e *encoder) encodeIntegrityConstraints() error {
	for _, c := range e.req.Schema.Constraints {
		rel, ok := e.baseTables[strings.ToLower(c.Table)]
		if !ok {
			continue
		}
		tbl, _ := e.req.Schema.TableByName(c.Table)
		colIdx := func(name string) int {
			for i, col := range tbl.Columns {
				if strings.EqualFold(col.Name, name) {
					return i
				}
			}
			return -1
		}

		switch c.Kind {
		case schema.ConstraintPrimaryKey:
			idxs := make([]int, 0, len(c.Columns))
			for _, cn := range c.Columns {
				if idx := colIdx(cn); idx >= 0 {
					idxs = append(idxs, idx)
				}
			}
			if len(idxs) == 0 {
				continue
			}
			// PK columns are NOT NULL on active rows and unique across active pairs.
			for i := 0; i < len(rel.Rows); i++ {
				for _, idx := range idxs {
					e.sc.Assert(Implies(Not(rel.Rows[i].Del), Not(rel.Rows[i].Cols[idx].IsNull)))
				}
				for j := i + 1; j < len(rel.Rows); j++ {
					var diffs []Term
					for _, idx := range idxs {
						diffs = append(diffs, Not(e.symValEqVal(rel.Rows[i].Cols[idx], rel.Rows[j].Cols[idx])))
					}
					e.sc.Assert(Implies(And(Not(rel.Rows[i].Del), Not(rel.Rows[j].Del)), Or(diffs...)))
				}
			}

		case schema.ConstraintUnique:
			idxs := make([]int, 0, len(c.Columns))
			for _, cn := range c.Columns {
				if idx := colIdx(cn); idx >= 0 {
					idxs = append(idxs, idx)
				}
			}
			if len(idxs) == 0 {
				continue
			}
			for i := 0; i < len(rel.Rows); i++ {
				for j := i + 1; j < len(rel.Rows); j++ {
					bothActive := And(Not(rel.Rows[i].Del), Not(rel.Rows[j].Del))
					if c.NullsNotDistinct {
						// PG15+ UNIQUE NULLS NOT DISTINCT: NULL equals NULL for uniqueness.
						var diffs []Term
						for _, idx := range idxs {
							diffs = append(diffs, Not(e.symValNullSafeEq(rel.Rows[i].Cols[idx], rel.Rows[j].Cols[idx])))
						}
						e.sc.Assert(Implies(bothActive, Or(diffs...)))
					} else {
						// Standard SQL UNIQUE: if any column in the key is NULL, rows are considered distinct.
						var allNonNull []Term
						var diffs []Term
						for _, idx := range idxs {
							allNonNull = append(allNonNull, Not(rel.Rows[i].Cols[idx].IsNull), Not(rel.Rows[j].Cols[idx].IsNull))
							diffs = append(diffs, Not(e.symValEqVal(rel.Rows[i].Cols[idx], rel.Rows[j].Cols[idx])))
						}
						e.sc.Assert(Implies(And(append([]Term{bothActive}, allNonNull...)...), Or(diffs...)))
					}
				}
			}

		case schema.ConstraintForeignKey:
			refRel, ok := e.baseTables[strings.ToLower(c.RefTable)]
			if !ok {
				continue
			}
			refTbl, _ := e.req.Schema.TableByName(c.RefTable)
			if len(c.Columns) != len(c.RefColumns) {
				continue
			}
			childIdxs := make([]int, len(c.Columns))
			refIdxs := make([]int, len(c.RefColumns))
			valid := true
			for k := range c.Columns {
				childIdxs[k] = colIdx(c.Columns[k])
				refIdxs[k] = -1
				for ri, rc := range refTbl.Columns {
					if strings.EqualFold(rc.Name, c.RefColumns[k]) {
						refIdxs[k] = ri
						break
					}
				}
				if childIdxs[k] < 0 || refIdxs[k] < 0 {
					valid = false
					break
				}
			}
			if !valid {
				continue
			}
			for i := 0; i < len(rel.Rows); i++ {
				// SQL MATCH SIMPLE: FK check applies iff all referencing columns are non-NULL.
				var childNonNull []Term
				for _, ci := range childIdxs {
					childNonNull = append(childNonNull, Not(rel.Rows[i].Cols[ci].IsNull))
				}
				var matchAny []Term
				for j := 0; j < len(refRel.Rows); j++ {
					conds := []Term{Not(refRel.Rows[j].Del)}
					for k := range childIdxs {
						cVal := rel.Rows[i].Cols[childIdxs[k]]
						rVal := refRel.Rows[j].Cols[refIdxs[k]]
						conds = append(conds, Not(rVal.IsNull), e.symValEqVal(cVal, rVal))
					}
					matchAny = append(matchAny, And(conds...))
				}
				antecedent := And(append([]Term{Not(rel.Rows[i].Del)}, childNonNull...)...)
				e.sc.Assert(Implies(antecedent, Or(matchAny...)))
			}

		case schema.ConstraintAutoInc:
			// A generator is not a constraint on stored values or row order.
			// Actual NOT NULL and key constraints are modeled separately.
			continue

		case schema.ConstraintCheck:
			if c.Check == nil {
				continue
			}
			for i := range rel.Rows {
				res, ok := e.evalCheckExpr(c.Check, tbl, rel.Rows[i])
				if !ok {
					continue
				}
				// In SQL, CHECK succeeds when expr is TRUE or UNKNOWN (NULL); fails only when FALSE.
				isFalse := And(Not(res.IsNull), Not(toBoolTerm(res.Val)))
				e.sc.Assert(Implies(Not(rel.Rows[i].Del), Not(isFalse)))
			}
		}
	}
	return nil
}

func (e *encoder) evalCheckExpr(chk *schema.CheckExpr, tbl *schema.Table, row SymTuple) (SymVal, bool) {
	if chk == nil {
		return SymVal{IsNull: False, Val: True, Type: schema.TypeBool}, true
	}
	colVal := func(name string) (SymVal, bool) {
		_, idx, ok := tbl.ColumnByName(name)
		if !ok || idx < 0 || idx >= len(row.Cols) {
			return SymVal{}, false
		}
		return row.Cols[idx], true
	}
	litVal := func(lit *schema.CheckLiteral, colType schema.DataType) SymVal {
		if lit == nil {
			return nullValOfType(colType)
		}
		switch {
		case lit.Exact != "":
			tp := schema.TypeFloat
			if lit.IsInt {
				tp = schema.TypeInt
			}
			value, ok := exactNumber(lit.Exact, dataTypeToSort(tp))
			if !ok {
				e.literalErr = fmt.Errorf("invalid numeric CHECK literal %q", lit.Exact)
				return nullValOfType(tp)
			}
			return SymVal{IsNull: False, Val: value, Type: tp}
		case lit.IsBool:
			return SymVal{IsNull: False, Val: BoolLit(lit.BoolVal), Type: schema.TypeBool}
		case lit.IsInt:
			return SymVal{IsNull: False, Val: IntLit(lit.IntVal), Type: schema.TypeInt}
		case lit.IsFloat:
			return SymVal{IsNull: False, Val: RealLit(lit.FloatVal), Type: schema.TypeFloat}
		case lit.IsString:
			if colType == schema.TypeDate {
				return SymVal{IsNull: False, Val: IntLit(e.internDate(lit.StrVal)), Type: colType}
			}
			if colType == schema.TypeTimestamp {
				return SymVal{IsNull: False, Val: IntLit(e.internTimestamp(lit.StrVal)), Type: colType}
			}
			return SymVal{IsNull: False, Val: IntLit(e.internString(lit.StrVal)), Type: schema.TypeString}
		default:
			return nullValOfType(colType)
		}
	}

	switch chk.Op {
	case schema.CheckAnd:
		acc := SymVal{IsNull: False, Val: True, Type: schema.TypeBool}
		for _, ch := range chk.Children {
			v, ok := e.evalCheckExpr(ch, tbl, row)
			if !ok {
				return SymVal{}, false
			}
			acc = e.applyBinary(ir.BinAnd, acc, v, schema.TypeBool)
		}
		return acc, true
	case schema.CheckOr:
		acc := SymVal{IsNull: False, Val: False, Type: schema.TypeBool}
		for _, ch := range chk.Children {
			v, ok := e.evalCheckExpr(ch, tbl, row)
			if !ok {
				return SymVal{}, false
			}
			acc = e.applyBinary(ir.BinOr, acc, v, schema.TypeBool)
		}
		return acc, true
	case schema.CheckNot:
		if len(chk.Children) != 1 {
			return SymVal{}, false
		}
		v, ok := e.evalCheckExpr(chk.Children[0], tbl, row)
		if !ok {
			return SymVal{}, false
		}
		return e.applyUnary(ir.UnaryNot, v, schema.TypeBool), true
	case schema.CheckIsNull:
		lhs, ok := colVal(chk.Column)
		if !ok {
			return SymVal{}, false
		}
		return e.applyUnary(ir.UnaryIsNull, lhs, schema.TypeBool), true
	case schema.CheckNotNull:
		lhs, ok := colVal(chk.Column)
		if !ok {
			return SymVal{}, false
		}
		return e.applyUnary(ir.UnaryIsNotNull, lhs, schema.TypeBool), true
	case schema.CheckEq, schema.CheckNeq, schema.CheckLt, schema.CheckLte, schema.CheckGt, schema.CheckGte:
		lhs, ok := colVal(chk.Column)
		if !ok {
			return SymVal{}, false
		}
		var rhs SymVal
		if chk.OtherCol != "" {
			rhs, ok = colVal(chk.OtherCol)
			if !ok {
				return SymVal{}, false
			}
		} else {
			rhs = litVal(chk.Literal, lhs.Type)
		}
		var op ir.BinaryOp
		switch chk.Op {
		case schema.CheckEq:
			op = ir.BinEq
		case schema.CheckNeq:
			op = ir.BinNeq
		case schema.CheckLt:
			op = ir.BinLt
		case schema.CheckLte:
			op = ir.BinLte
		case schema.CheckGt:
			op = ir.BinGt
		case schema.CheckGte:
			op = ir.BinGte
		}
		return e.applyBinary(op, lhs, rhs, schema.TypeBool), true
	case schema.CheckIn:
		lhs, ok := colVal(chk.Column)
		if !ok {
			return SymVal{}, false
		}
		acc := SymVal{IsNull: False, Val: False, Type: schema.TypeBool}
		for i := range chk.Literals {
			rv := litVal(&chk.Literals[i], lhs.Type)
			acc = e.applyBinary(ir.BinOr, acc, e.applyBinary(ir.BinEq, lhs, rv, schema.TypeBool), schema.TypeBool)
		}
		return acc, true
	case schema.CheckBetween:
		lhs, ok := colVal(chk.Column)
		if !ok {
			return SymVal{}, false
		}
		lo := litVal(chk.Low, lhs.Type)
		hi := litVal(chk.High, lhs.Type)
		ge := e.applyBinary(ir.BinGte, lhs, lo, schema.TypeBool)
		le := e.applyBinary(ir.BinLte, lhs, hi, schema.TypeBool)
		return e.applyBinary(ir.BinAnd, ge, le, schema.TypeBool), true
	default:
		return SymVal{}, false
	}
}

// An expression's IR node is shared by all its outer rows, but not across
// encoders/bounds. A nil entry marks a plan that depends on the caller.
type subqueryMemo struct {
	rel      *SymRel
	rejected []rejection
}

func (e *encoder) evalSubquery(q ir.Query, row SymTuple) (*SymRel, error) {
	memo, known := e.subqueries[q]
	if !known && !e.req.CheckOverflow && len(e.cteEnv) == 0 {
		p := encodingPlan{req: e.req, closed: true}
		p.query(q, 1)
		if p.closed && !p.hasSort {
			memo = &subqueryMemo{}
		}
		e.subqueries[q] = memo
	}
	if memo == nil || len(e.cteEnv) != 0 {
		e.outerRows = append(e.outerRows, row)
		sub, err := e.evalQuery(q)
		e.outerRows = e.outerRows[:len(e.outerRows)-1]
		return sub, err
	}
	if memo.rel == nil {
		// Closed plans cannot raise guarded errors. Materialize lineage
		// independently of the first outer row (which may be deleted).
		outer, start := e.active, len(e.trace.rejected)
		e.active = True
		rel, err := e.evalQuery(q)
		e.active = outer
		if err != nil {
			return nil, err
		}
		memo.rel = rel
		memo.rejected = append([]rejection(nil), e.trace.rejected[start:]...)
		e.trace.rejected = e.trace.rejected[:start]
	}
	for _, r := range memo.rejected {
		r.query = e.curQuery
		r.inputDel = e.observe(Or(Not(e.active), Var(r.inputDel, SortBool)))
		e.trace.rejected = append(e.trace.rejected, r)
	}
	return memo.rel, nil
}

func (e *encoder) evalQuery(q ir.Query) (*SymRel, error) {
	// Expression subqueries attach to their enclosing operator only.
	mark := len(e.trace.subqueries)
	defer func() { e.trace.subqueries = e.trace.subqueries[:mark] }()
	switch n := q.(type) {
	case *ir.With:
		saved := make(map[string]*SymRel, len(e.cteEnv))
		for k, v := range e.cteEnv {
			saved[k] = v
		}
		for _, cte := range n.CTEs {
			rel, err := e.evalQuery(cte.Query)
			if err != nil {
				return nil, fmt.Errorf("cte %s: %w", cte.Name, err)
			}
			e.cteEnv[cte.Name] = rel
		}
		res, err := e.evalQuery(n.Main)
		e.cteEnv = saved
		return res, err

	case *ir.Scan:
		if cteRel, ok := e.cteEnv[n.Table]; ok {
			return &SymRel{Attrs: n.Attrs, Rows: cteRel.Rows}, nil
		}
		baseRel, ok := e.baseTables[n.Table]
		if !ok {
			return nil, fmt.Errorf("unknown relation %q", n.Table)
		}
		return &SymRel{Attrs: n.Attrs, Rows: baseRel.Rows}, nil

	case *ir.ArrayScan:
		return e.evalArrayScan(n)

	case *ir.Values:
		rows := make([]SymTuple, len(n.Rows))
		emptyTuple := SymTuple{Del: False}
		for i, rowExprs := range n.Rows {
			cols := make([]SymVal, len(rowExprs))
			for j, ex := range rowExprs {
				v, err := e.evalExpr(ex, emptyTuple)
				if err != nil {
					return nil, err
				}
				cols[j] = e.coerceType(v, n.Attrs[j].Type)
			}
			rows[i] = SymTuple{Del: False, Cols: cols, why: derive("VALUES")}
		}
		return &SymRel{Attrs: n.Attrs, Rows: rows}, nil

	case *ir.Rename:
		in, err := e.evalQuery(n.Input)
		if err != nil {
			return nil, err
		}
		return &SymRel{Attrs: n.Attrs, Rows: in.Rows}, nil

	case *ir.Filter:
		in, err := e.evalQuery(n.Input)
		if err != nil {
			return nil, err
		}
		rows := make([]SymTuple, len(in.Rows))
		for i, r := range in.Rows {
			mark := len(e.trace.subqueries)
			pred, err := e.evalExpr(n.Pred, r)
			if err != nil {
				return nil, err
			}
			predTrue := And(Not(pred.IsNull), toBoolTerm(pred.Val))
			del := e.sc.Bind("fdel", Or(r.Del, Not(predTrue)))
			why := e.trace.finish("WHERE", r.why, mark)
			e.recordRejection(why, r.Del, del, pred.IsNull)
			rows[i] = SymTuple{Del: del, Cols: r.Cols, why: why}
		}
		return &SymRel{Attrs: in.Attrs, Rows: rows}, nil

	case *ir.Project:
		if j, ok := n.Input.(*ir.Join); ok {
			if fields := directProjection(n, j); fields != nil {
				return e.evalJoin(j, n.Attrs, fields)
			}
		}
		in, err := e.evalQuery(n.Input)
		if err != nil {
			return nil, err
		}
		hasWin := false
		for _, it := range n.Items {
			if containsWindowExpr(it.Expr) {
				hasWin = true
				break
			}
		}
		if hasWin {
			out, err := e.evalProjectWithWindows(n, in)
			if err != nil {
				return nil, err
			}
			for i := range out.Rows {
				out.Rows[i].why = derive("WINDOW", in.Rows[i].why)
			}
			return out, nil
		}
		rows := make([]SymTuple, len(in.Rows))
		for i, r := range in.Rows {
			mark := len(e.trace.subqueries)
			cols := make([]SymVal, len(n.Items))
			for j, it := range n.Items {
				v, err := e.evalExpr(it.Expr, r)
				if err != nil {
					return nil, err
				}
				cols[j] = e.bindVal("p", v)
			}
			rows[i] = SymTuple{Del: r.Del, Cols: cols, why: e.trace.finish("SELECT", r.why, mark)}
		}
		rel := &SymRel{Attrs: n.Attrs, Rows: rows}
		if n.Distinct {
			rel = e.deduplicate(rel)
		}
		return rel, nil

	case *ir.Join:
		return e.evalJoin(n, n.Attrs, nil)

	case *ir.Aggregate:
		return e.evalAggregate(n)

	case *ir.SetOp:
		return e.evalSetOp(n)

	case *ir.Sort:
		return e.evalSort(n)

	case *ir.Limit:
		return e.evalLimit(n)

	default:
		return nil, fmt.Errorf("unsupported IR query node %T", q)
	}
}

func (e *encoder) evalJoin(j *ir.Join, attrs []ir.Attr, fields []int) (*SymRel, error) {
	left, err := e.evalQuery(j.Left)
	if err != nil {
		return nil, err
	}
	if j.Lateral {
		return e.evalLateralJoin(j, left)
	}
	right, err := e.evalQuery(j.Right)
	if err != nil {
		return nil, err
	}

	nL, nR := len(left.Rows), len(right.Rows)
	nullLeftCols := makeNullCols(left.Attrs)
	nullRightCols := makeNullCols(right.Attrs)

	// Precompute match matrix: match[i][k] is true iff left[i] and right[k] are both active and satisfy ON.
	match := make([][]Term, nL)
	var rows []SymTuple
	emit := func(row SymTuple) {
		if fields != nil {
			cols := make([]SymVal, len(fields))
			for i, idx := range fields {
				cols[i] = row.Cols[idx]
			}
			row.Cols = cols
		}
		rows = append(rows, row)
	}
	keyed := e.keyJoins[j]
	for i := 0; i < nL; i++ {
		match[i] = make([]Term, nR)
		for k := 0; k < nR; k++ {
			combined := make([]SymVal, 0, len(left.Rows[i].Cols)+len(right.Rows[k].Cols))
			combined = append(combined, left.Rows[i].Cols...)
			combined = append(combined, right.Rows[k].Cols...)
			bothActive := And(Not(left.Rows[i].Del), Not(right.Rows[k].Del))

			mark := len(e.trace.subqueries)
			onTrue := True
			if j.On != nil {
				pv, err := e.evalExpr(j.On, SymTuple{Del: Not(bothActive), Cols: combined})
				if err != nil {
					return nil, err
				}
				onTrue = And(Not(pv.IsNull), toBoolTerm(pv.Val))
			}
			m := e.sc.Bind("jm", And(bothActive, onTrue))
			match[i][k] = m
			if !keyed {
				why := derive(string(j.Type)+" JOIN", left.Rows[i].why, right.Rows[k].why)
				emit(SymTuple{Del: Not(m), Cols: combined, why: e.trace.finish("ON", why, mark)})
			}
		}
		if keyed {
			row := e.keyedRow(left.Rows[i], right, match[i])
			row.why = derive(string(j.Type)+" JOIN", left.Rows[i].why, e.members("ON", right.Rows, match[i]))
			emit(row)
		}
	}

	if j.Type == ir.JoinLeft || j.Type == ir.JoinFull {
		for i := 0; i < nL; i++ {
			anyMatch := Or(match[i]...)
			padDel := e.sc.Bind("ljd", Or(left.Rows[i].Del, anyMatch))
			combined := make([]SymVal, 0, len(left.Rows[i].Cols)+len(nullRightCols))
			combined = append(combined, left.Rows[i].Cols...)
			combined = append(combined, nullRightCols...)
			emit(SymTuple{Del: padDel, Cols: combined, why: derive("JOIN (unmatched left)", left.Rows[i].why)})
		}
	}

	if j.Type == ir.JoinRight || j.Type == ir.JoinFull {
		for k := 0; k < nR; k++ {
			colMatches := make([]Term, nL)
			for i := 0; i < nL; i++ {
				colMatches[i] = match[i][k]
			}
			anyMatch := Or(colMatches...)
			padDel := e.sc.Bind("rjd", Or(right.Rows[k].Del, anyMatch))
			combined := make([]SymVal, 0, len(nullLeftCols)+len(right.Rows[k].Cols))
			combined = append(combined, nullLeftCols...)
			combined = append(combined, right.Rows[k].Cols...)
			emit(SymTuple{Del: padDel, Cols: combined, why: derive("JOIN (unmatched right)", right.Rows[k].why)})
		}
	}

	return &SymRel{Attrs: attrs, Rows: rows}, nil
}

func (e *encoder) evalAggregate(agg *ir.Aggregate) (*SymRel, error) {
	in, err := e.evalQuery(agg.Input)
	if err != nil {
		return nil, err
	}

	// Case 1: Global aggregation (no GROUP BY) — always produces 1 candidate row even on empty input!
	if len(agg.GroupBy) == 0 {
		member := make([]Term, len(in.Rows))
		for i, r := range in.Rows {
			member[i] = Not(r.Del)
		}
		row, err := e.evalGroup(agg, SymTuple{Del: False}, in.Rows, member)
		if err != nil {
			return nil, err
		}
		return &SymRel{Attrs: agg.Attrs, Rows: []SymTuple{row}}, nil
	}

	// Case 2: GROUP BY — each row i is a canonical group representative if active and
	// no earlier active row k < i shares the same NULL-safe group key tuple.
	n := len(in.Rows)
	groupKeys := make([][]SymVal, n)
	for i, r := range in.Rows {
		keys := make([]SymVal, len(agg.GroupBy))
		for g, ge := range agg.GroupBy {
			kv, err := e.evalExpr(ge, r)
			if err != nil {
				return nil, err
			}
			keys[g] = e.bindVal("gk", kv)
		}
		groupKeys[i] = keys
	}

	sameGroup := make([][]Term, n)
	for i := 0; i < n; i++ {
		sameGroup[i] = make([]Term, n)
		sameGroup[i][i] = True
	}
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			eqs := make([]Term, len(agg.GroupBy))
			for g := range agg.GroupBy {
				eqs[g] = e.symValNullSafeEq(groupKeys[i][g], groupKeys[j][g])
			}
			sg := e.sc.Bind("sg", And(eqs...))
			sameGroup[i][j] = sg
			sameGroup[j][i] = sg
		}
	}

	outRows := make([]SymTuple, n)
	for i := 0; i < n; i++ {
		var earlierSame []Term
		for k := 0; k < i; k++ {
			earlierSame = append(earlierSame, And(Not(in.Rows[k].Del), sameGroup[i][k]))
		}
		isRep := e.sc.Bind("rep", And(Not(in.Rows[i].Del), Not(Or(earlierSame...))))

		member := make([]Term, n)
		for j := 0; j < n; j++ {
			member[j] = e.sc.Bind("mem", And(Not(in.Rows[j].Del), sameGroup[i][j]))
		}

		rep := in.Rows[i]
		rep.Del = Not(isRep)
		outRows[i], err = e.evalGroup(agg, rep, in.Rows, member)
		if err != nil {
			return nil, err
		}
	}

	rel := &SymRel{Attrs: agg.Attrs, Rows: outRows}
	if agg.Distinct {
		rel = e.deduplicate(rel)
	}
	return rel, nil
}

// Evaluate scalar expressions over a group with the ordinary expression evaluator.
// Aggregate arguments run on group members before HAVING or scalar CASE guards.
func (e *encoder) evalGroup(agg *ir.Aggregate, rep SymTuple, rows []SymTuple, member []Term) (SymTuple, error) {
	rep.group = &groupScope{rows: rows, member: member, active: And(e.active, Not(rep.Del))}
	op := "AGGREGATE"
	if len(agg.GroupBy) > 0 {
		op = "GROUP BY"
	}
	why := e.members(op, rows, member)
	mark := len(e.trace.subqueries)
	if agg.Having != nil {
		hv, err := e.evalExpr(agg.Having, rep)
		if err != nil {
			return SymTuple{}, err
		}
		inputDel := rep.Del
		rep.Del = e.sc.Bind("ahav", Or(rep.Del, hv.IsNull, Not(toBoolTerm(hv.Val))))
		why = e.trace.finish("HAVING", why, mark)
		e.recordRejection(why, inputDel, rep.Del, hv.IsNull)
	}
	cols := make([]SymVal, len(agg.Items))
	for k, it := range agg.Items {
		v, err := e.evalExpr(it.Expr, rep)
		if err != nil {
			return SymTuple{}, err
		}
		cols[k] = e.bindVal("ag", v)
	}
	return SymTuple{Del: rep.Del, Cols: cols, why: e.trace.finish("SELECT", why, mark)}, nil
}

func (e *encoder) evalAggFunc(a *ir.AggExpr, rows []SymTuple, member []Term) (SymVal, error) {
	if ir.IsCollection(a.Type) {
		return e.evalCollection(a, rows, member)
	}
	n := len(rows)
	if a.Func == ir.AggCount && a.Star {
		terms := make([]Term, n)
		for i := 0; i < n; i++ {
			terms[i] = Ite(member[i], One, Zero)
		}
		return SymVal{IsNull: False, Val: e.sc.Bind("cnt", Add(terms...)), Type: schema.TypeInt, BitWidth: 64}, nil
	}

	vals := make([]SymVal, n)
	effActive := make([]Term, n)
	for i := 0; i < n; i++ {
		row := rows[i]
		row.Del = Not(member[i])
		v, err := e.evalExpr(a.Arg, row)
		if err != nil {
			return SymVal{}, err
		}
		vals[i] = v
		active := And(member[i], Not(v.IsNull))
		if a.Distinct {
			var dupEarlier []Term
			for k := 0; k < i; k++ {
				dupEarlier = append(dupEarlier, And(member[k], Not(vals[k].IsNull), e.symValEqVal(vals[k], v)))
			}
			active = And(active, Not(Or(dupEarlier...)))
		}
		effActive[i] = e.sc.Bind("aa", active)
	}

	countTerms := make([]Term, n)
	for i := 0; i < n; i++ {
		countTerms[i] = Ite(effActive[i], One, Zero)
	}
	nonNullCount := e.sc.Bind("nnc", Add(countTerms...))
	anyNonNull := Or(effActive...)

	switch a.Func {
	case ir.AggCount:
		return SymVal{IsNull: False, Val: nonNullCount, Type: schema.TypeInt, BitWidth: 64}, nil

	case ir.AggSum:
		sumTerms := make([]Term, n)
		tp := a.Type
		fixed := n > 0
		for _, v := range vals {
			// PostgreSQL SUM(int2/int4) returns int8; SUM(int8) is numeric.
			if v.Type == schema.TypeFloat || v.BitWidth == 64 || e.req.Dialect == dialect.MySQL {
				tp = schema.TypeFloat
			}
			fixed = fixed && v.HasFixedScale && v.Scale == vals[0].Scale && v.Scale >= 0
		}
		res := SymVal{IsNull: Not(anyNonNull), Type: tp}
		for i, v := range vals {
			value := v.Val
			if fixed {
				value = v.ScaledInt
			}
			sumTerms[i] = Ite(effActive[i], value, defaultZeroForSort(value.Sort))
		}
		res.Val = e.sc.Bind("sum", Add(sumTerms...))
		if fixed {
			res.HasFixedScale, res.Scale, res.ScaledInt = true, vals[0].Scale, res.Val
			res.Val = RealDiv(ToReal(res.Val), Pow10RealTerm(res.Scale))
		} else if tp == schema.TypeFloat {
			res.Val = ToReal(res.Val)
		} else {
			res.BitWidth = 64
			e.recordIntOverflow(res)
		}
		return res, nil

	case ir.AggAvg:
		sumTerms := make([]Term, n)
		for i := 0; i < n; i++ {
			sumTerms[i] = Ite(effActive[i], ToReal(vals[i].Val), RealLit(0))
		}
		total := e.sc.Bind("asum", Add(sumTerms...))
		avg := e.sc.Bind("avg", RealDiv(total, ToReal(nonNullCount)))
		return SymVal{
			IsNull: Not(anyNonNull),
			Val:    avg,
			Type:   schema.TypeFloat,
		}, nil

	case ir.AggMin, ir.AggMax:
		res := nullValOfType(a.Type)
		for i := 0; i < n; i++ {
			v := e.coerceType(vals[i], a.Type)
			var better Term
			if a.Func == ir.AggMin {
				better = e.lessThan(v, res)
			} else {
				better = e.lessThan(res, v)
			}
			take := And(effActive[i], Or(res.IsNull, better))
			v.IsNull = False
			res = e.bindVal("mm", iteSymVal(take, v, res))
		}
		return res, nil

	case ir.AggBoolAnd:
		var conds []Term
		for i := 0; i < n; i++ {
			conds = append(conds, Implies(effActive[i], toBoolTerm(vals[i].Val)))
		}
		return SymVal{
			IsNull: Not(anyNonNull),
			Val:    e.sc.Bind("band", And(conds...)),
			Type:   schema.TypeBool,
		}, nil

	case ir.AggBoolOr:
		var conds []Term
		for i := 0; i < n; i++ {
			conds = append(conds, And(effActive[i], toBoolTerm(vals[i].Val)))
		}
		return SymVal{
			IsNull: Not(anyNonNull),
			Val:    e.sc.Bind("bor", Or(conds...)),
			Type:   schema.TypeBool,
		}, nil

	default:
		return SymVal{}, fmt.Errorf("unsupported aggregate function %s", a.Func)
	}
}

func (e *encoder) evalSetOp(s *ir.SetOp) (*SymRel, error) {
	left, err := e.evalQuery(s.Left)
	if err != nil {
		return nil, err
	}
	right, err := e.evalQuery(s.Right)
	if err != nil {
		return nil, err
	}

	// Align column types across branches (e.g. INT UNION FLOAT -> FLOAT).
	outAttrs := make([]ir.Attr, len(s.Attrs))
	copy(outAttrs, s.Attrs)
	for c := range outAttrs {
		if c < len(right.Attrs) && (outAttrs[c].Type == schema.TypeFloat || right.Attrs[c].Type == schema.TypeFloat) {
			outAttrs[c].Type = schema.TypeFloat
		}
	}
	coerceRow := func(r SymTuple) SymTuple {
		cols := make([]SymVal, len(outAttrs))
		for c := range outAttrs {
			cols[c] = e.coerceType(r.Cols[c], outAttrs[c].Type)
		}
		return SymTuple{Del: r.Del, Cols: cols, why: derive(string(s.Op), r.why)}
	}

	lRows := make([]SymTuple, len(left.Rows))
	for i, r := range left.Rows {
		lRows[i] = coerceRow(r)
	}
	rRows := make([]SymTuple, len(right.Rows))
	for i, r := range right.Rows {
		rRows[i] = coerceRow(r)
	}

	switch s.Op {
	case ir.SetUnionAll:
		all := append(lRows, rRows...)
		return &SymRel{Attrs: outAttrs, Rows: all}, nil

	case ir.SetUnion:
		all := append(lRows, rRows...)
		return e.deduplicate(&SymRel{Attrs: outAttrs, Rows: all}), nil

	case ir.SetIntersect:
		rows := make([]SymTuple, len(lRows))
		for i, r := range lRows {
			inRight := e.rowExistsIn(r, rRows)
			dupLeft := e.rowExistsIn(r, lRows[:i])
			del := e.sc.Bind("isd", Or(r.Del, dupLeft, Not(inRight)))
			rows[i] = SymTuple{Del: del, Cols: r.Cols, why: e.intersection(r, rRows)}
		}
		return &SymRel{Attrs: outAttrs, Rows: rows}, nil

	case ir.SetIntersectAll:
		rows := make([]SymTuple, len(lRows))
		for i, r := range lRows {
			occLeft := e.rowMultiplicity(r, lRows[:i+1])
			occRight := e.rowMultiplicity(r, rRows)
			del := e.sc.Bind("isad", Or(r.Del, Gt(occLeft, occRight)))
			rows[i] = SymTuple{Del: del, Cols: r.Cols, why: e.intersection(r, rRows)}
		}
		return &SymRel{Attrs: outAttrs, Rows: rows}, nil

	case ir.SetExcept:
		rows := make([]SymTuple, len(lRows))
		for i, r := range lRows {
			inRight := e.rowExistsIn(r, rRows)
			dupLeft := e.rowExistsIn(r, lRows[:i])
			del := e.sc.Bind("exd", Or(r.Del, dupLeft, inRight))
			rows[i] = SymTuple{Del: del, Cols: r.Cols, why: r.why}
		}
		return &SymRel{Attrs: outAttrs, Rows: rows}, nil

	case ir.SetExceptAll:
		rows := make([]SymTuple, len(lRows))
		for i, r := range lRows {
			occLeft := e.rowMultiplicity(r, lRows[:i+1])
			occRight := e.rowMultiplicity(r, rRows)
			del := e.sc.Bind("exad", Or(r.Del, Lte(occLeft, occRight)))
			rows[i] = SymTuple{Del: del, Cols: r.Cols, why: r.why}
		}
		return &SymRel{Attrs: outAttrs, Rows: rows}, nil

	default:
		return nil, fmt.Errorf("unsupported set operation %s", s.Op)
	}
}

func (e *encoder) evalSort(s *ir.Sort) (*SymRel, error) {
	in, err := e.evalQuery(s.Input)
	if err != nil {
		return nil, err
	}
	n := len(in.Rows)
	if n <= 1 {
		return in, nil
	}

	// Precompute sort keys for every row, then run a comparator sorting network
	// that moves active rows to the front in dialect-accurate key order (respecting NULLS FIRST/LAST).
	keys := make([][]SymVal, n)
	for i, r := range in.Rows {
		ks := make([]SymVal, len(s.Keys))
		for k, key := range s.Keys {
			v, err := e.evalExpr(key.Expr, r)
			if err != nil {
				return nil, err
			}
			ks[k] = e.bindVal("sk", v)
		}
		keys[i] = ks
	}
	rows := slices.Clone(in.Rows)
	e.sortRows(rows, keys, s.Keys)
	for i := range rows {
		rows[i].why = derive("ORDER BY", rows[i].why)
	}
	return &SymRel{Attrs: in.Attrs, Rows: rows}, nil
}

func (e *encoder) sortRows(rows []SymTuple, keys [][]SymVal, spec []ir.OrderKey) {
	// Bubble/insertion comparator network: O(N^2) compare-swaps (tiny for bounded N).
	for i := range rows {
		for j := i + 1; j < len(rows); j++ {
			swap := e.sc.Bind("swp", e.comesBefore(rows[j].Del, keys[j], rows[i].Del, keys[i], spec))
			rows[i], rows[j] = e.iteTuple(swap, rows[j], rows[i]), e.iteTuple(swap, rows[i], rows[j])
			keys[i], keys[j] = e.iteVals(swap, keys[j], keys[i]), e.iteVals(swap, keys[i], keys[j])
		}
	}
}

// comesBefore returns true iff row A strictly precedes row B under OrderKeys
// (deleted rows always sort strictly after active rows).
func (e *encoder) comesBefore(delA Term, keysA []SymVal, delB Term, keysB []SymVal, spec []ir.OrderKey) Term {
	// Active before deleted; deleted never precedes anything.
	activeBeforeDel := And(Not(delA), delB)
	bothActive := And(Not(delA), Not(delB))

	lexLt := e.keysStrictlyBefore(keysA, keysB, spec)
	return Or(activeBeforeDel, And(bothActive, lexLt))
}

func (e *encoder) checkLimitInput(v SymVal, value Term) {
	negative := And(Not(v.IsNull), Lt(value, Zero))
	if e.curQuery == 1 {
		e.sc.Assert(Not(negative))
	} else {
		// A rewrite cannot remove a valid source input by using it in LIMIT.
		e.rewriteLimitErrors = append(e.rewriteLimitErrors, negative)
	}
}

func (e *encoder) evalLimit(lim *ir.Limit) (*SymRel, error) {
	in, err := e.evalQuery(lim.Input)
	if err != nil {
		return nil, err
	}

	offsetTerm := IntLit(lim.Offset)
	if lim.OffsetExpr != nil {
		ov, err := e.evalExpr(lim.OffsetExpr, SymTuple{Del: False})
		if err != nil {
			return nil, err
		}
		ovInt := ToInt(ov.Val)
		// SQL requires OFFSET >= 0 when non-NULL; NULL OFFSET behaves like 0 in Postgres.
		e.checkLimitInput(ov, ovInt)
		offsetTerm = e.sc.Bind("soff", Ite(ov.IsNull, Zero, ovInt))
	}

	var countTerm Term
	var countIsNull Term
	hasCount := false
	if lim.CountExpr != nil {
		cv, err := e.evalExpr(lim.CountExpr, SymTuple{Del: False})
		if err != nil {
			return nil, err
		}
		cvInt := ToInt(cv.Val)
		// SQL requires LIMIT >= 0 when non-NULL; NULL LIMIT means unlimited.
		e.checkLimitInput(cv, cvInt)
		countTerm = e.sc.Bind("slim", cvInt)
		countIsNull = cv.IsNull
		hasCount = true
	} else if lim.Count != nil {
		countTerm = IntLit(*lim.Count)
		countIsNull = False
		hasCount = true
	}

	rows := make([]SymTuple, len(in.Rows))
	ranks, _ := e.activeRanks(in.Rows)
	for i, r := range in.Rows {
		rank := ranks[i]
		keep := And(Not(r.Del), Gte(rank, offsetTerm))
		if hasCount {
			keep = And(keep, Or(countIsNull, Lt(rank, Add(offsetTerm, countTerm))))
		}
		rows[i] = SymTuple{Del: e.sc.Bind("ldel", Not(keep)), Cols: r.Cols, why: derive("LIMIT/OFFSET", r.why)}
		e.recordRejection(rows[i].why, r.Del, rows[i].Del, False)
	}
	return &SymRel{Attrs: in.Attrs, Rows: rows}, nil
}

func (e *encoder) evalExpr(ex ir.Expr, row SymTuple) (SymVal, error) {
	outer := e.active
	defer func() { e.active = outer }()
	if row.Del != False {
		e.active = And(outer, Not(row.Del))
		row.Del = False // child expressions already inherit this guard
	}
	switch n := ex.(type) {
	case *ir.AggExpr:
		if row.group == nil {
			return SymVal{}, fmt.Errorf("aggregate outside group")
		}
		e.active = row.group.active
		return e.evalAggFunc(n, row.group.rows, row.group.member)
	case *ir.WindowExpr:
		if vals, ok := row.windows[n]; ok && row.windowIdx < len(vals) {
			return vals[row.windowIdx], nil
		}
		return SymVal{}, fmt.Errorf("window expression not precomputed")

	case *ir.ColRef:
		if n.OuterDepth > 0 {
			if n.OuterDepth > len(e.outerRows) {
				return SymVal{}, fmt.Errorf("correlated outer depth %d exceeds outer stack (%d)", n.OuterDepth, len(e.outerRows))
			}
			outerRow := e.outerRows[len(e.outerRows)-n.OuterDepth]
			if n.Index < 0 || n.Index >= len(outerRow.Cols) {
				return SymVal{}, fmt.Errorf("correlated column index %d out of bounds", n.Index)
			}
			return outerRow.Cols[n.Index], nil
		}
		if n.Index < 0 || n.Index >= len(row.Cols) {
			return SymVal{}, fmt.Errorf("column index %d out of bounds (row has %d cols)", n.Index, len(row.Cols))
		}
		return row.Cols[n.Index], nil

	case *ir.Literal:
		if n.IsNull {
			return nullValOfType(n.Type), nil
		}
		if n.Exact != "" {
			v, ok := exactNumber(n.Exact, dataTypeToSort(n.Type))
			if !ok {
				return SymVal{}, fmt.Errorf("invalid numeric literal %q", n.Exact)
			}
			if n.Type == schema.TypeInt {
				return SymVal{IsNull: False, Val: v, Type: n.Type, BitWidth: 64, Unsigned: true}, nil
			}
			return SymVal{IsNull: False, Val: v, Type: n.Type}, nil
		}
		switch n.Type {
		case schema.TypeBool:
			return SymVal{IsNull: False, Val: BoolLit(n.BoolVal), Type: schema.TypeBool}, nil
		case schema.TypeInt:
			width := 32
			if n.IntVal < -1<<31 || n.IntVal >= 1<<31 {
				width = 64
			}
			return SymVal{IsNull: False, Val: IntLit(n.IntVal), Type: schema.TypeInt, BitWidth: width}, nil
		case schema.TypeFloat:
			return SymVal{IsNull: False, Val: RealLit(n.FloatVal), Type: schema.TypeFloat}, nil
		case schema.TypeString:
			return SymVal{IsNull: False, Val: IntLit(e.internString(n.StrVal)), Type: schema.TypeString}, nil
		case schema.TypeDate:
			return SymVal{IsNull: False, Val: IntLit(e.internDate(n.StrVal)), Type: schema.TypeDate}, nil
		case schema.TypeTimestamp:
			return SymVal{IsNull: False, Val: IntLit(e.internTimestamp(n.StrVal)), Type: schema.TypeTimestamp}, nil
		default:
			return SymVal{IsNull: False, Val: IntLit(n.IntVal), Type: schema.TypeInt}, nil
		}

	case *ir.ParamRef:
		if n.IsArray {
			return SymVal{}, fmt.Errorf("array parameter %q cannot be modeled as a scalar", n.Name)
		}
		return e.getOrCreateParam(n), nil

	case *ir.ArrayAnyExpr:
		return e.evalArrayAny(n, row)

	case *ir.ArrayCardinalityExpr:
		return e.evalArrayCardinality(n), nil

	case *ir.FuncExpr:
		return e.evalFuncExpr(n, row)

	case *ir.UnaryExpr:
		a, err := e.evalExpr(n.Arg, row)
		if err != nil {
			return SymVal{}, err
		}
		// PostgreSQL can lower NOT IN / NOT EXISTS as a separate unary NOT.
		if n.Op == ir.UnaryNot {
			switch n.Arg.(type) {
			case *ir.InSubqueryExpr, *ir.ExistsExpr:
				sub := e.trace.subqueries[len(e.trace.subqueries)-1]
				sub.op = "NOT " + sub.op
			}
		}
		return e.applyUnary(n.Op, a, n.Type), nil

	case *ir.BinaryExpr:
		l, err := e.evalExpr(n.Left, row)
		if err != nil {
			return SymVal{}, err
		}
		if n.Op == ir.BinAnd {
			e.active = And(e.active, Or(l.IsNull, toBoolTerm(l.Val)))
		} else if n.Op == ir.BinOr {
			e.active = And(e.active, Or(l.IsNull, Not(toBoolTerm(l.Val))))
		}
		r, err := e.evalExpr(n.Right, row)
		if err != nil {
			return SymVal{}, err
		}
		return e.applyBinary(n.Op, l, r, n.Type), nil

	case *ir.CaseExpr:
		res := nullValOfType(n.Type)
		remaining := True
		start := e.active
		for _, when := range n.Whens {
			c, err := e.evalExpr(when.Cond, row)
			if err != nil {
				return SymVal{}, err
			}
			match := And(Not(c.IsNull), toBoolTerm(c.Val))
			take := And(remaining, match)
			e.active = And(start, take)
			v, err := e.evalExpr(when.Result, row)
			if err != nil {
				return SymVal{}, err
			}
			res = iteSymVal(take, e.coerceType(v, n.Type), res)
			remaining = e.sc.Bind("remaining", And(remaining, Not(match)))
			e.active = And(start, remaining)
		}
		if n.Else != nil {
			v, err := e.evalExpr(n.Else, row)
			if err != nil {
				return SymVal{}, err
			}
			res = iteSymVal(remaining, e.coerceType(v, n.Type), res)
		}
		return res, nil

	case *ir.CoalesceExpr:
		res := nullValOfType(n.Type)
		for _, arg := range n.Args {
			v, err := e.evalExpr(arg, row)
			if err != nil {
				return SymVal{}, err
			}
			res = e.bindVal("co", iteSymVal(res.IsNull, e.coerceType(v, n.Type), res))
			e.active = And(e.active, v.IsNull)
		}
		return res, nil

	case *ir.NullIfExpr:
		l, err := e.evalExpr(n.Left, row)
		if err != nil {
			return SymVal{}, err
		}
		r, err := e.evalExpr(n.Right, row)
		if err != nil {
			return SymVal{}, err
		}
		eq := And(Not(l.IsNull), Not(r.IsNull), e.symValEqVal(l, r))
		return iteSymVal(eq, nullValOfType(l.Type), l), nil

	case *ir.CastExpr:
		if n.Precision > 1000 || n.Scale < -1000 || n.Scale > 1000 {
			return SymVal{}, fmt.Errorf("unsupported numeric precision or scale (%d,%d)", n.Precision, n.Scale)
		}
		a, err := e.evalExpr(n.Arg, row)
		if err != nil {
			return SymVal{}, err
		}
		return e.applyCast(n, a), nil

	case *ir.RoundExpr:
		if n.Scale < -1000 || n.Scale > 1000 {
			return SymVal{}, fmt.Errorf("unsupported ROUND scale %d", n.Scale)
		}
		a, err := e.evalExpr(n.Arg, row)
		if err != nil {
			return SymVal{}, err
		}
		return e.applyRound(a, n.Scale), nil

	case *ir.InListExpr:
		lhs, err := e.evalExpr(n.Expr, row)
		if err != nil {
			return SymVal{}, err
		}
		// Exact SQL 3VL IN semantics: OR over (lhs = item_i), then NOT if n.Not.
		acc := SymVal{IsNull: False, Val: False, Type: schema.TypeBool}
		for _, item := range n.List {
			rv, err := e.evalExpr(item, row)
			if err != nil {
				return SymVal{}, err
			}
			cmp := e.applyBinary(ir.BinEq, lhs, rv, schema.TypeBool)
			acc = e.applyBinary(ir.BinOr, acc, cmp, schema.TypeBool)
		}
		if n.Not {
			acc = e.applyUnary(ir.UnaryNot, acc, schema.TypeBool)
		}
		return acc, nil

	case *ir.InSubqueryExpr:
		return e.evalSubqueryComparison(n, row, func(arg ir.Expr) (SymVal, error) {
			return e.evalExpr(arg, row)
		})

	case *ir.ExistsExpr:
		// EXISTS observes presence only. A plain projection such as SELECT
		// 1/x is not evaluated; do not report errors in its target list.
		input := n.Subquery
		if proj, ok := input.(*ir.Project); ok {
			input = proj.Input
		}
		sub, err := e.evalSubquery(input, row)
		if err != nil {
			return SymVal{}, err
		}
		activeTerms := make([]Term, len(sub.Rows))
		for i, r := range sub.Rows {
			activeTerms[i] = Not(r.Del)
		}
		exVal := e.sc.Bind("ex", Or(activeTerms...))
		op := "EXISTS"
		if n.Not {
			op = "NOT EXISTS"
			exVal = Not(exVal)
		}
		e.trace.subqueries = append(e.trace.subqueries, e.members(op, sub.Rows, activeTerms))
		return SymVal{IsNull: False, Val: exVal, Type: schema.TypeBool}, nil

	case *ir.ScalarSubqueryExpr:
		sub, err := e.evalSubquery(n.Subquery, row)
		if err != nil {
			return SymVal{}, err
		}
		// SQL requires scalar subquery to return at most 1 row whenever outer row is active.
		countTerms := make([]Term, len(sub.Rows))
		for i, r := range sub.Rows {
			countTerms[i] = Ite(Not(r.Del), One, Zero)
		}
		e.recordError(errCardinality, Gt(Add(countTerms...), One))

		res := nullValOfType(n.Type)
		active := make([]Term, len(sub.Rows))
		for i := len(sub.Rows) - 1; i >= 0; i-- {
			v := e.coerceType(sub.Rows[i].Cols[0], n.Type)
			active[i] = Not(sub.Rows[i].Del)
			res = iteSymVal(active[i], v, res)
		}
		e.trace.subqueries = append(e.trace.subqueries, e.members("SCALAR SUBQUERY", sub.Rows, active))
		return res, nil

	default:
		return SymVal{}, fmt.Errorf("unsupported IR expression %T", ex)
	}
}

func (e *encoder) applyUnary(op ir.UnaryOp, a SymVal, outType schema.DataType) SymVal {
	switch op {
	case ir.UnaryNot:
		return SymVal{IsNull: a.IsNull, Val: Not(toBoolTerm(a.Val)), Type: schema.TypeBool}
	case ir.UnaryIsNull:
		return SymVal{IsNull: False, Val: a.IsNull, Type: schema.TypeBool}
	case ir.UnaryIsNotNull:
		return SymVal{IsNull: False, Val: Not(a.IsNull), Type: schema.TypeBool}
	case ir.UnaryIsTrue:
		return SymVal{IsNull: False, Val: And(Not(a.IsNull), toBoolTerm(a.Val)), Type: schema.TypeBool}
	case ir.UnaryIsNotTrue:
		return SymVal{IsNull: False, Val: Or(a.IsNull, Not(toBoolTerm(a.Val))), Type: schema.TypeBool}
	case ir.UnaryIsFalse:
		return SymVal{IsNull: False, Val: And(Not(a.IsNull), Not(toBoolTerm(a.Val))), Type: schema.TypeBool}
	case ir.UnaryIsNotFalse:
		return SymVal{IsNull: False, Val: Or(a.IsNull, toBoolTerm(a.Val)), Type: schema.TypeBool}
	case ir.UnaryNeg:
		res := SymVal{IsNull: a.IsNull, Val: Neg(a.Val), Type: outType, BitWidth: a.BitWidth}
		if e.req.Dialect == dialect.MySQL && res.Type == schema.TypeInt {
			res.BitWidth = 64
		}
		e.recordIntOverflow(res)
		return res
	case ir.UnaryAbs:
		res := SymVal{IsNull: a.IsNull, Val: Abs(a.Val), Type: outType, BitWidth: a.BitWidth, Unsigned: a.Unsigned}
		if e.req.Dialect == dialect.MySQL && res.Type == schema.TypeInt {
			res.BitWidth = 64
		}
		e.recordIntOverflow(res)
		return res
	default:
		return a
	}
}

func (e *encoder) applyBinary(op ir.BinaryOp, l, r SymVal, outType schema.DataType) SymVal {
	// 3VL formulas duplicate their operands. Bound the inline size before
	// combining them, especially for long IN lists, ANY and nested predicates.
	if len(l.Val.Raw)+len(l.IsNull.Raw) > 128 {
		l = e.bindVal("lhs", l)
	}
	if len(r.Val.Raw)+len(r.IsNull.Raw) > 128 {
		r = e.bindVal("rhs", r)
	}
	switch op {
	case ir.BinAnd:
		// Kleene 3VL AND: FALSE AND NULL = FALSE; TRUE AND NULL = NULL.
		lb, rb := toBoolTerm(l.Val), toBoolTerm(r.Val)
		lFalse := And(Not(l.IsNull), Not(lb))
		rFalse := And(Not(r.IsNull), Not(rb))
		isFalse := Or(lFalse, rFalse)
		isTrue := And(Not(l.IsNull), Not(r.IsNull), lb, rb)
		isNull := And(Not(isFalse), Or(l.IsNull, r.IsNull))
		return SymVal{IsNull: isNull, Val: isTrue, Type: schema.TypeBool}

	case ir.BinOr:
		// Kleene 3VL OR: TRUE OR NULL = TRUE; FALSE OR NULL = NULL.
		lb, rb := toBoolTerm(l.Val), toBoolTerm(r.Val)
		lTrue := And(Not(l.IsNull), lb)
		rTrue := And(Not(r.IsNull), rb)
		isTrue := Or(lTrue, rTrue)
		isNull := And(Not(isTrue), Or(l.IsNull, r.IsNull))
		return SymVal{IsNull: isNull, Val: isTrue, Type: schema.TypeBool}

	case ir.BinNullSafeEq:
		return SymVal{IsNull: False, Val: e.symValNullSafeEq(l, r), Type: schema.TypeBool}

	case ir.BinIsDistinctFrom:
		return SymVal{IsNull: False, Val: Not(e.symValNullSafeEq(l, r)), Type: schema.TypeBool}

	case ir.BinEq:
		return SymVal{IsNull: Or(l.IsNull, r.IsNull), Val: e.symValEqVal(l, r), Type: schema.TypeBool}
	case ir.BinNeq:
		return SymVal{IsNull: Or(l.IsNull, r.IsNull), Val: Not(e.symValEqVal(l, r)), Type: schema.TypeBool}
	case ir.BinLt:
		return SymVal{IsNull: Or(l.IsNull, r.IsNull), Val: e.lessThan(l, r), Type: schema.TypeBool}
	case ir.BinLte:
		return SymVal{IsNull: Or(l.IsNull, r.IsNull), Val: Not(e.lessThan(r, l)), Type: schema.TypeBool}
	case ir.BinGt:
		return SymVal{IsNull: Or(l.IsNull, r.IsNull), Val: e.lessThan(r, l), Type: schema.TypeBool}
	case ir.BinGte:
		return SymVal{IsNull: Or(l.IsNull, r.IsNull), Val: Not(e.lessThan(l, r)), Type: schema.TypeBool}

	case ir.BinAdd, ir.BinSub, ir.BinMul:
		res := SymVal{IsNull: Or(l.IsNull, r.IsNull), Type: outType}
		switch op {
		case ir.BinAdd:
			res.Val = Add(l.Val, r.Val)
		case ir.BinSub:
			res.Val = Sub(l.Val, r.Val)
		case ir.BinMul:
			res.Val = Mul(l.Val, r.Val)
		}
		if res.Val.Sort == SortReal {
			res.Type = schema.TypeFloat
		} else if e.req.Dialect == dialect.MySQL {
			res.BitWidth, res.Unsigned = 64, l.Unsigned || r.Unsigned
		} else {
			res.BitWidth = max(l.BitWidth, r.BitWidth)
		}
		e.recordIntOverflow(res)
		return res

	case ir.BinDiv, ir.BinIntDiv, ir.BinMod:
		divZero := Eq(r.Val, Zero)
		if e.req.Dialect == dialect.Postgres {
			e.recordError(errDivisionByZero, And(Not(l.IsNull), Not(r.IsNull), divZero))
		}
		isNull := Or(l.IsNull, r.IsNull, divZero)
		intArgs := l.Val.Sort == SortInt && r.Val.Sort == SortInt
		if op == ir.BinDiv && (!e.req.Dialect.IntegerDivisionTruncates() || !intArgs) {
			return SymVal{IsNull: isNull, Val: RealDiv(l.Val, r.Val), Type: schema.TypeFloat}
		}
		// DIV and MOD truncate the quotient, not each operand.
		var quotient Term
		if intArgs {
			quotient = TruncIntDiv(l.Val, r.Val)
		} else {
			quotient = ToInt(RealDiv(l.Val, r.Val))
		}
		if op == ir.BinMod {
			return SymVal{IsNull: isNull, Val: Sub(l.Val, Mul(r.Val, quotient)), Type: outType, BitWidth: l.BitWidth, Unsigned: l.Unsigned}
		}
		res := SymVal{IsNull: isNull, Val: quotient, Type: schema.TypeInt, BitWidth: max(l.BitWidth, r.BitWidth)}
		if e.req.Dialect == dialect.MySQL {
			res.BitWidth, res.Unsigned = 64, l.Unsigned || r.Unsigned
		}
		e.recordIntOverflow(res)
		return res

	default:
		return SymVal{IsNull: True, Val: Zero, Type: outType}
	}
}

// Bag equivalence (VeriEQL OOPSLA'24 §4.4, Eq. 1–2):
// Every active tuple in R1 or R2 appears with equal multiplicity in R1 and R2.
func (e *encoder) encodeBagEquivalence(r1, r2 *SymRel) Term {
	var checks []Term
	for _, row := range r1.Rows {
		m1 := e.rowMultiplicityStrict(row, r1.Rows)
		m2 := e.rowMultiplicityStrict(row, r2.Rows)
		checks = append(checks, Implies(Not(row.Del), Eq(m1, m2)))
	}
	for _, row := range r2.Rows {
		m1 := e.rowMultiplicityStrict(row, r1.Rows)
		m2 := e.rowMultiplicityStrict(row, r2.Rows)
		checks = append(checks, Implies(Not(row.Del), Eq(m1, m2)))
	}
	return And(checks...)
}

// Share each prefix sum with the next rank instead of rebuilding it from zero.
func (e *encoder) activeRanks(rows []SymTuple) ([]Term, Term) {
	ranks := make([]Term, len(rows))
	total := Zero
	for i, row := range rows {
		ranks[i] = total
		total = e.sc.Bind("rank", Add(total, Ite(Not(row.Del), One, Zero)))
	}
	return ranks, total
}

// List equivalence (VeriEQL OOPSLA'24 §4.4, Eq. 3–4):
// Equal number of active rows, and active rows at equal 0-based rank are column-wise NULL-safe equal.
func (e *encoder) encodeListEquivalence(r1, r2 *SymRel) Term {
	ranks1, tot1 := e.activeRanks(r1.Rows)
	ranks2, tot2 := e.activeRanks(r2.Rows)
	checks := []Term{Eq(tot1, tot2)}
	for i, a := range r1.Rows {
		for j, b := range r2.Rows {
			samePos := And(Not(a.Del), Not(b.Del), Eq(ranks1[i], ranks2[j]))
			checks = append(checks, Implies(samePos, symTupleNullSafeEqStrict(a, b)))
		}
	}
	return And(checks...)
}

func (e *encoder) deduplicate(rel *SymRel) *SymRel {
	rows := make([]SymTuple, len(rel.Rows))
	for i, r := range rel.Rows {
		dupEarlier := e.rowExistsIn(r, rel.Rows[:i])
		rows[i] = SymTuple{Del: e.sc.Bind("ddel", Or(r.Del, dupEarlier)), Cols: r.Cols, why: derive("DISTINCT", r.why)}
		e.recordRejection(rows[i].why, r.Del, rows[i].Del, False)
	}
	return &SymRel{Attrs: rel.Attrs, Rows: rows}
}

func (e *encoder) rowExistsIn(target SymTuple, rows []SymTuple) Term {
	if len(rows) == 0 {
		return False
	}
	terms := make([]Term, len(rows))
	for i, r := range rows {
		terms[i] = And(Not(r.Del), e.symTupleNullSafeEq(target, r))
	}
	return Or(terms...)
}

func (e *encoder) rowMultiplicity(target SymTuple, rows []SymTuple) Term {
	if len(rows) == 0 {
		return Zero
	}
	terms := make([]Term, len(rows))
	for i, r := range rows {
		terms[i] = Ite(And(Not(r.Del), e.symTupleNullSafeEq(target, r)), One, Zero)
	}
	return e.sc.Bind("mul", Add(terms...))
}

func (e *encoder) rowMultiplicityStrict(target SymTuple, rows []SymTuple) Term {
	if len(rows) == 0 {
		return Zero
	}
	terms := make([]Term, len(rows))
	for i, r := range rows {
		terms[i] = Ite(And(Not(r.Del), symTupleNullSafeEqStrict(target, r)), One, Zero)
	}
	return e.sc.Bind("muls", Add(terms...))
}

func (e *encoder) bindOutputVars(prefix string, rows []SymTuple, vars *[]string) []boundRow {
	bound := make([]boundRow, len(rows))
	for i, r := range rows {
		dv := e.sc.DeclareConst(fmt.Sprintf("out_%s_del_%d", prefix, i), SortBool)
		e.sc.Assert(Eq(dv, r.Del))
		*vars = append(*vars, dv.Raw)

		br := boundRow{
			delVar:  dv.Raw,
			nullVar: make([]string, len(r.Cols)),
			valVar:  make([]string, len(r.Cols)),
			types:   make([]schema.DataType, len(r.Cols)),
		}
		for c, col := range r.Cols {
			nv := e.sc.DeclareConst(fmt.Sprintf("out_%s_null_%d_%d", prefix, i, c), SortBool)
			e.sc.Assert(Eq(nv, col.IsNull))
			vv := e.sc.DeclareConst(fmt.Sprintf("out_%s_val_%d_%d", prefix, i, c), col.Val.Sort)
			e.sc.Assert(Eq(vv, col.Val))
			*vars = append(*vars, nv.Raw, vv.Raw)
			br.nullVar[c] = nv.Raw
			br.valVar[c] = vv.Raw
			br.types[c] = col.Type
		}
		bound[i] = br
	}
	return bound
}

func (e *encoder) bindVal(prefix string, v SymVal) SymVal {
	v.IsNull = e.sc.Bind(prefix+"n", v.IsNull)
	v.Val = e.sc.Bind(prefix+"v", v.Val)
	return v
}

func (e *encoder) coerceType(v SymVal, target schema.DataType) SymVal {
	if target == schema.TypeUnknown || v.Type == target {
		return v
	}
	switch target {
	case schema.TypeFloat:
		return SymVal{IsNull: v.IsNull, Val: ToReal(v.Val), Type: schema.TypeFloat}
	case schema.TypeInt:
		// The actual numeric type (e.g. SUM(bigint)) may only be known
		// after evaluating the argument. Only an explicit cast may narrow it.
		if v.Type == schema.TypeFloat {
			return v
		}
		return SymVal{IsNull: v.IsNull, Val: ToInt(v.Val), Type: schema.TypeInt}
	case schema.TypeBool:
		return SymVal{IsNull: v.IsNull, Val: toBoolTerm(v.Val), Type: schema.TypeBool}
	case schema.TypeDate:
		if v.Type == schema.TypeTimestamp {
			return SymVal{IsNull: v.IsNull, Val: floorDiv(v.Val, microsPerDay), Type: schema.TypeDate}
		}
		return SymVal{IsNull: v.IsNull, Val: v.Val, Type: schema.TypeDate}
	case schema.TypeTimestamp:
		if v.Type == schema.TypeDate {
			return SymVal{IsNull: v.IsNull, Val: Mul(v.Val, IntLit(microsPerDay)), Type: schema.TypeTimestamp}
		}
		return SymVal{IsNull: v.IsNull, Val: v.Val, Type: schema.TypeTimestamp}
	default:
		return SymVal{
			IsNull:          v.IsNull,
			Val:             v.Val,
			Type:            target,
			Collation:       v.Collation,
			CaseSensitive:   v.CaseSensitive,
			ExplicitCase:    v.ExplicitCase,
			ExplicitCollate: v.ExplicitCollate,
		}
	}
}

func (e *encoder) iteTuple(cond Term, a, b SymTuple) SymTuple {
	cols := make([]SymVal, len(a.Cols))
	for i := range a.Cols {
		cols[i] = e.bindVal("st", iteSymVal(cond, a.Cols[i], b.Cols[i]))
	}
	return SymTuple{
		Del:  e.sc.Bind("sd", Ite(cond, a.Del, b.Del)),
		Cols: cols,
		why:  &lineage{guard: e.observe(cond), inputs: []*lineage{a.why, b.why}},
	}
}

func (e *encoder) iteVals(cond Term, a, b []SymVal) []SymVal {
	out := make([]SymVal, len(a))
	for i := range a {
		out[i] = e.bindVal("sk", iteSymVal(cond, a[i], b[i]))
	}
	return out
}

func iteSymVal(cond Term, a, b SymVal) SymVal {
	tp := a.Type
	if tp == schema.TypeUnknown {
		tp = b.Type
	}
	if tp == schema.TypeInt && b.Type == schema.TypeFloat {
		tp = schema.TypeFloat
	}
	if tp == schema.TypeFloat {
		a.Val, b.Val = ToReal(a.Val), ToReal(b.Val)
	}
	cs := a.CaseSensitive
	ec := a.ExplicitCase
	coll := a.Collation
	if !ec && b.ExplicitCase || !a.ExplicitCollate && b.ExplicitCollate {
		cs = b.CaseSensitive
		ec = b.ExplicitCase
		coll = b.Collation
	}
	return SymVal{
		IsNull:        Ite(cond, a.IsNull, b.IsNull),
		Val:           Ite(cond, a.Val, b.Val),
		Type:          tp,
		BitWidth:      max(a.BitWidth, b.BitWidth),
		Unsigned:      a.Unsigned || b.Unsigned,
		Collation:     coll,
		CaseSensitive: cs,
		ExplicitCase:  ec, ExplicitCollate: a.ExplicitCollate || b.ExplicitCollate,
	}
}

func alignTemporalVals(l, r SymVal) (Term, Term) {
	if l.Type == schema.TypeTimestamp && r.Type == schema.TypeDate {
		return l.Val, Mul(r.Val, IntLit(microsPerDay))
	}
	if l.Type == schema.TypeDate && r.Type == schema.TypeTimestamp {
		return Mul(l.Val, IntLit(microsPerDay)), r.Val
	}
	return l.Val, r.Val
}

func (e *encoder) symValEqVal(a, b SymVal) Term {
	if a.Type == schema.TypeString || b.Type == schema.TypeString {
		c := e.collation(a, b)
		if !e.parameterPredicate && !c.identity {
			equal := Eq(e.stringKey(c, a.Val), e.stringKey(c, b.Val))
			if a.json != nil || b.json != nil {
				// No non-null JSON value can compare equal to JSON null,
				// even if the abstract comparison keys coincide.
				equal = And(equal, Eq(Eq(a.Val, e.jsonNull()), Eq(b.Val, e.jsonNull())))
			}
			return equal
		}
		return Eq(a.Val, b.Val)
	}
	av, bv := alignTemporalVals(a, b)
	return Eq(av, bv)
}

func (e *encoder) symValNullSafeEq(a, b SymVal) Term {
	return Or(
		And(a.IsNull, b.IsNull),
		And(Not(a.IsNull), Not(b.IsNull), e.symValEqVal(a, b)),
	)
}

func (e *encoder) symTupleNullSafeEq(a, b SymTuple) Term {
	n := min(len(a.Cols), len(b.Cols))
	eqs := make([]Term, n)
	for i := 0; i < n; i++ {
		eqs[i] = e.symValNullSafeEq(a.Cols[i], b.Cols[i])
	}
	return And(eqs...)
}

func symValNullSafeEqStrict(a, b SymVal) Term {
	av, bv := alignTemporalVals(a, b)
	return Or(
		And(a.IsNull, b.IsNull),
		And(Not(a.IsNull), Not(b.IsNull), Eq(av, bv)),
	)
}

func symTupleNullSafeEqStrict(a, b SymTuple) Term {
	n := min(len(a.Cols), len(b.Cols))
	eqs := make([]Term, n)
	for i := 0; i < n; i++ {
		eqs[i] = symValNullSafeEqStrict(a.Cols[i], b.Cols[i])
	}
	return And(eqs...)
}

// getOrCreateParam returns the shared universally quantified SMT symbolic value for a query parameter.
func (e *encoder) getOrCreateParam(p *ir.ParamRef) SymVal {
	key := strings.ToLower(p.Name)
	if existing, ok := e.params[key]; ok {
		// Upgrade metadata if a later occurrence provides a more specific type/collation.
		if p.Type != schema.TypeUnknown && existing.Type == schema.TypeUnknown {
			existing.Type = p.Type
		}
		if p.Collation != "" && existing.Collation == "" {
			existing.Collation = p.Collation
			existing.CaseSensitive = schema.IsCollationCaseSensitive(e.req.Dialect, "", p.Collation)
			existing.ExplicitCase = true
		}
		e.params[key] = existing
		return existing
	}

	tp := p.Type
	if tp == schema.TypeUnknown {
		tp = schema.TypeInt
	}
	valSort := dataTypeToSort(tp)
	san := fmt.Sprintf("%x", key)
	var isNull Term
	if !p.Nullable {
		isNull = False
	} else {
		isNull = e.sc.DeclareConst("pnull_"+san, SortBool)
	}
	val := e.sc.DeclareConst("pval_"+san, valSort)
	zeroVal := defaultZeroForSort(valSort)
	if p.Nullable {
		e.sc.Assert(Implies(isNull, Eq(val, zeroVal)))
	}

	sv := SymVal{
		IsNull:        isNull,
		Val:           val,
		Type:          tp,
		BitWidth:      p.BitWidth,
		Unsigned:      p.Unsigned,
		Precision:     p.Precision,
		Scale:         p.Scale,
		Collation:     p.Collation,
		CaseSensitive: schema.IsCollationCaseSensitive(e.req.Dialect, "", p.Collation),
		ExplicitCase:  p.Collation != "",
	}

	e.applyInputBounds(key, False, &sv)
	e.applyTemporalColumnBounds(schema.Column{Type: tp}, False, isNull, val)

	e.params[key] = sv
	e.paramOrder = append(e.paramOrder, key)
	return sv
}

// getOrCreateArray returns a bounded symbolic 1-column relation modeling an array parameter ($1::T[] / sqlc.slice).
func (e *encoder) getOrCreateArray(name string, elemType schema.DataType, nullable bool, bitWidth int) *SymArray {
	key := strings.ToLower(name)
	if existing, ok := e.arrays[key]; ok {
		return existing
	}
	tp := elemType
	if tp == schema.TypeUnknown {
		tp = schema.TypeInt
	}
	valSort := dataTypeToSort(tp)
	san := fmt.Sprintf("%x", key)
	var arrNull Term = False
	if nullable {
		arrNull = e.sc.DeclareConst("arrnull_"+san, SortBool)
	}
	bound := e.req.ArrayBound
	if bound <= 0 {
		bound = DefaultArrayBound
	}
	if e.req.Parameters != nil {
		if p, ok := e.req.Parameters.Inputs[key]; ok && p.MaxLength != nil {
			bound = *p.MaxLength
		}
	}
	elems := make([]SymTuple, bound)
	zeroVal := defaultZeroForSort(valSort)
	for i := range elems {
		del := e.sc.DeclareConst(fmt.Sprintf("arrdel_%s_%d", san, i), SortBool)
		isNull := e.sc.DeclareConst(fmt.Sprintf("arrelnull_%s_%d", san, i), SortBool)
		val := e.sc.DeclareConst(fmt.Sprintf("arrelval_%s_%d", san, i), valSort)
		// If the whole array is NULL, all element slots are deleted.
		e.sc.Assert(Implies(arrNull, del))
		e.sc.Assert(Implies(del, And(Not(isNull), Eq(val, zeroVal))))
		e.sc.Assert(Implies(isNull, Eq(val, zeroVal)))
		e.applyTemporalColumnBounds(schema.Column{Type: tp}, del, isNull, val)
		if i > 0 {
			e.sc.Assert(Implies(elems[i-1].Del, del))
		}
		elems[i] = SymTuple{
			Del: del,
			Cols: []SymVal{{
				IsNull:   isNull,
				Val:      val,
				Type:     tp,
				BitWidth: bitWidth,
			}},
		}
		if e.req.Parameters != nil {
			if p, ok := e.req.Parameters.Inputs[key]; ok {
				el := &elems[i].Cols[0]
				el.Precision, el.Scale, el.Unsigned = p.Precision, p.Scale, p.Unsigned
			}
		}
		e.applyInputBounds(key, del, &elems[i].Cols[0])
	}
	arr := &SymArray{
		Name:     key,
		IsNull:   arrNull,
		ElemType: tp,
		Elems:    elems,
	}
	e.arrays[key] = arr
	e.arrayOrder = append(e.arrayOrder, key)
	return arr
}

func (e *encoder) evalArrayAny(n *ir.ArrayAnyExpr, row SymTuple) (SymVal, error) {
	lhs, err := e.evalExpr(n.Elem, row)
	if err != nil {
		return SymVal{}, err
	}
	elemType := n.ElemType
	if elemType == schema.TypeUnknown {
		elemType = lhs.Type
	}
	arr := e.getOrCreateArray(n.ArrayParam, elemType, n.Nullable, n.BitWidth)

	if n.All {
		// Exact SQL 3VL ALL: TRUE on empty array, FALSE if any active element yields FALSE,
		// NULL if array itself is NULL or no FALSE and at least one NULL comparison.
		acc := SymVal{IsNull: False, Val: True, Type: schema.TypeBool}
		for _, el := range arr.Elems {
			cmp := e.applyBinary(n.Op, lhs, el.Cols[0], schema.TypeBool)
			activeCmp := iteSymVal(Not(el.Del), cmp, SymVal{IsNull: False, Val: True, Type: schema.TypeBool})
			acc = e.bindVal("arrall", e.applyBinary(ir.BinAnd, acc, activeCmp, schema.TypeBool))
		}
		return iteSymVal(arr.IsNull, nullValOfType(schema.TypeBool), acc), nil
	}

	// Exact SQL 3VL ANY: FALSE on empty array, TRUE if any active element yields TRUE,
	// NULL if array itself is NULL or no TRUE and at least one NULL comparison.
	acc := SymVal{IsNull: False, Val: False, Type: schema.TypeBool}
	for _, el := range arr.Elems {
		cmp := e.applyBinary(n.Op, lhs, el.Cols[0], schema.TypeBool)
		activeCmp := iteSymVal(Not(el.Del), cmp, SymVal{IsNull: False, Val: False, Type: schema.TypeBool})
		acc = e.bindVal("arrany", e.applyBinary(ir.BinOr, acc, activeCmp, schema.TypeBool))
	}
	return iteSymVal(arr.IsNull, nullValOfType(schema.TypeBool), acc), nil
}

func (e *encoder) evalArrayCardinality(n *ir.ArrayCardinalityExpr) SymVal {
	arr := e.getOrCreateArray(n.ArrayParam, n.ElemType, n.Nullable, n.BitWidth)
	terms := make([]Term, len(arr.Elems))
	for i, el := range arr.Elems {
		terms[i] = Ite(Not(el.Del), One, Zero)
	}
	cnt := e.sc.Bind("arrcnt", Add(terms...))
	isNull := arr.IsNull
	if n.NullOnEmpty {
		isNull = Or(arr.IsNull, Eq(cnt, Zero))
	}
	return SymVal{IsNull: isNull, Val: cnt, Type: schema.TypeInt}
}

// evalFuncExpr encodes a total deterministic scalar function/operator as an SMT uninterpreted function.
func (e *encoder) evalFuncExpr(fn *ir.FuncExpr, row SymTuple) (SymVal, error) {
	args := make([]SymVal, len(fn.Args))
	for i, a := range fn.Args {
		v, err := e.evalExpr(a, row)
		if err != nil {
			return SymVal{}, err
		}
		args[i] = v
	}
	return e.applyFuncExprVals(fn, args), nil
}

func (e *encoder) applyFuncExprVals(fn *ir.FuncExpr, args []SymVal) SymVal {
	if (fn.Name == "greatest" || fn.Name == "least") && len(args) > 0 {
		ordered := func(t schema.DataType) bool {
			return t == schema.TypeInt || t == schema.TypeFloat || t == schema.TypeDate || t == schema.TypeTimestamp
		}
		result := nullValOfType(fn.Type)
		for _, arg := range args {
			if !ordered(fn.Type) || !ordered(arg.Type) && arg.IsNull != True {
				return e.opaqueFunction(fn, args)
			}
			x := e.coerceType(arg, fn.Type)
			take := e.lessThan(result, x)
			if fn.Name == "least" {
				take = e.lessThan(x, result)
			}
			result = e.bindVal("extreme", iteSymVal(And(Not(x.IsNull), Or(result.IsNull, take)), x, result))
		}
		if fn.StrictNull {
			for _, arg := range args {
				result.IsNull = Or(result.IsNull, arg.IsNull)
			}
		}
		return result
	}
	if v, ok := e.textFunction(fn, args); ok {
		return v
	}
	if v, ok := e.applyTemporalFunc(fn, args); ok {
		return v
	}
	if v, ok := e.jsonFunction(fn, args); ok {
		return v
	}
	return e.opaqueFunction(fn, args)
}

func (e *encoder) opaqueFunction(fn *ir.FuncExpr, args []SymVal) SymVal {
	retType := fn.Type
	if retType == schema.TypeUnknown {
		retType = schema.TypeString
	}
	retSort := dataTypeToSort(retType)

	// Canonicalize the hidden value behind NULL, but pass the NULL bit too:
	// non-strict calls must distinguish NULL from a real zero/false. Include
	// SQL types and collation, since dates, strings and integers all use Int.
	argSorts := make([]Sort, 0, len(args)*2)
	argTerms := make([]Term, 0, len(args)*2)
	nulls := make([]Term, len(args))
	var sig strings.Builder
	fmt.Fprintf(&sig, "uf_%x_%x", fn.Name, retType)
	for i, a := range args {
		argSorts = append(argSorts, SortBool, a.Val.Sort)
		argTerms = append(argTerms, a.IsNull, Ite(a.IsNull, defaultZeroForSort(a.Val.Sort), a.Val))
		nulls[i] = a.IsNull
		fmt.Fprintf(&sig, "_%s_%x_%x_%t_%t", a.Val.Sort, a.Type, a.Collation, a.CaseSensitive, a.json != nil)
	}
	ufName := sig.String()
	e.sc.DeclareFun(ufName, argSorts, retSort)
	isNull, nullable := e.functionNulls(fn, args, nulls)
	if nullable {
		e.sc.DeclareFun(ufName+"_null", argSorts, SortBool)
		isNull = Or(isNull, ApplyFun(ufName+"_null", SortBool, argTerms...))
	}
	val := e.sc.Bind("uf", ApplyFun(ufName, retSort, argTerms...))
	return SymVal{IsNull: isNull, Val: val, Type: retType}
}

func makeNullCols(attrs []ir.Attr) []SymVal {
	out := make([]SymVal, len(attrs))
	for i, a := range attrs {
		out[i] = nullValOfType(a.Type)
		out[i].BitWidth, out[i].Unsigned = a.BitWidth, a.Unsigned
	}
	return out
}

func nullValOfType(t schema.DataType) SymVal {
	return SymVal{
		IsNull: True,
		Val:    defaultZeroForSort(dataTypeToSort(t)),
		Type:   t,
	}
}

func dataTypeToSort(t schema.DataType) Sort {
	switch t {
	case schema.TypeBool:
		return SortBool
	case schema.TypeFloat:
		return SortReal
	default:
		return SortInt
	}
}

func defaultZeroForSort(s Sort) Term {
	switch s {
	case SortBool:
		return False
	case SortReal:
		return RealLit(0)
	default:
		return Zero
	}
}

func toBoolTerm(t Term) Term {
	if t.Sort == SortBool {
		return t
	}
	if t.Sort == SortReal {
		return Neq(t, RealLit(0))
	}
	return Neq(t, Zero)
}

func isConstTerm(t Term) bool {
	return t.Raw == "true" || t.Raw == "false" || t.Raw == "0" || t.Raw == "0.0"
}

func sanitizeSMT(s string) string {
	var b strings.Builder
	for _, r := range s {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
		}
	}
	return b.String()
}

func slicesEqualAny(a, b []any) bool {
	return slices.EqualFunc(a, b, func(x, y any) bool {
		return fmt.Sprintf("%v", x) == fmt.Sprintf("%v", y)
	})
}
