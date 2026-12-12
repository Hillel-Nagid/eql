package ir

import (
	"fmt"
	"strings"

	"eql/pkg/schema"
)

// Attr describes a single output column of a relational operator.
type Attr struct {
	Table         string          // qualifier / alias (lowercased), may be empty for computed columns
	Name          string          // column name or alias (lowercased)
	Label         string          // case-preserving output label for application contracts
	RawType       string          // database type when known, including domains and string types
	Type          schema.DataType // logical data type
	Nullable      bool            // conservative nullability hint
	BitWidth      int             // optional integer bit width (16/32/64)
	Unsigned      bool
	Precision     int    // optional DECIMAL/NUMERIC precision
	Scale         int    // optional DECIMAL/NUMERIC scale
	Collation     string // optional SQL collation (e.g. utf8mb4_bin, C)
	QualifiedOnly bool   // original USING/NATURAL key; visible as t.key or t.* only
}

// Query is a node in the typed relational algebra IR (based on VeriEQL OOPSLA'24 Fig. 4).
type Query interface {
	isQuery()
	OutputAttrs() []Attr
}

// Scan reads a base table from the schema (or a CTE bound in the current WITH scope).
type Scan struct {
	Table string // canonical lowercased table/CTE name
	Alias string // alias in FROM clause (defaults to Table)
	Attrs []Attr
}

func (*Scan) isQuery()              {}
func (s *Scan) OutputAttrs() []Attr { return s.Attrs }

// Values represents a PostgreSQL/SQL inline VALUES table (VALUES (1, 'a'), (2, 'b')).
type Values struct {
	Alias string
	Rows  [][]Expr
	Attrs []Attr
}

func (*Values) isQuery()              {}
func (v *Values) OutputAttrs() []Attr { return v.Attrs }

// Filter represents selection σ_pred(Input).
type Filter struct {
	Input Query
	Pred  Expr
}

func (*Filter) isQuery()              {}
func (f *Filter) OutputAttrs() []Attr { return f.Input.OutputAttrs() }

// ProjectItem is a single output expression in SELECT.
type ProjectItem struct {
	Expr  Expr
	Alias string
	Label string
	Type  schema.DataType
}

// Project represents projection Π_L(Input) without aggregation (or simple global aggregation when HasAgg=true).
type Project struct {
	Input    Query
	Items    []ProjectItem
	Distinct bool
	Attrs    []Attr
}

func (*Project) isQuery()              {}
func (p *Project) OutputAttrs() []Attr { return p.Attrs }

// Rename represents ρ_alias(Input) (e.g. derived table `(SELECT ...) AS sub`).
type Rename struct {
	Input Query
	Alias string
	Attrs []Attr
}

func (*Rename) isQuery()              {}
func (r *Rename) OutputAttrs() []Attr { return r.Attrs }

// JoinType identifies the join semantics.
type JoinType string

const (
	JoinCross JoinType = "CROSS"
	JoinInner JoinType = "INNER"
	JoinLeft  JoinType = "LEFT"
	JoinRight JoinType = "RIGHT"
	JoinFull  JoinType = "FULL"
)

// Join represents Q1 ⊗_on Q2 (including LATERAL correlated joins).
type Join struct {
	Type    JoinType
	Left    Query
	Right   Query
	On      Expr // nil for CROSS JOIN
	Lateral bool // true when Right may reference columns of Left at OuterDepth=1
	Attrs   []Attr
}

func (*Join) isQuery()              {}
func (j *Join) OutputAttrs() []Attr { return j.Attrs }

// WindowFrameMode specifies ROWS vs RANGE window framing.
type WindowFrameMode string

const (
	FrameRange WindowFrameMode = "RANGE"
	FrameRows  WindowFrameMode = "ROWS"
)

// WindowBoundKind specifies a window frame boundary.
type WindowBoundKind string

const (
	BoundUnboundedPreceding WindowBoundKind = "UNBOUNDED_PRECEDING"
	BoundPreceding          WindowBoundKind = "PRECEDING"
	BoundCurrentRow         WindowBoundKind = "CURRENT_ROW"
	BoundFollowing          WindowBoundKind = "FOLLOWING"
	BoundUnboundedFollowing WindowBoundKind = "UNBOUNDED_FOLLOWING"
)

// WindowBound is one endpoint of a window frame.
type WindowBound struct {
	Kind   WindowBoundKind
	Offset int64 // used when Kind is BoundPreceding or BoundFollowing
}

// WindowFrame specifies a window frame (ROWS/RANGE BETWEEN Start AND End).
type WindowFrame struct {
	Mode  WindowFrameMode
	Start WindowBound
	End   WindowBound
}

// WindowFunc identifies a supported SQL window function.
type WindowFunc string

const (
	WinRowNumber  WindowFunc = "ROW_NUMBER"
	WinRank       WindowFunc = "RANK"
	WinDenseRank  WindowFunc = "DENSE_RANK"
	WinCount      WindowFunc = "COUNT"
	WinSum        WindowFunc = "SUM"
	WinAvg        WindowFunc = "AVG"
	WinMin        WindowFunc = "MIN"
	WinMax        WindowFunc = "MAX"
	WinLag        WindowFunc = "LAG"
	WinLead       WindowFunc = "LEAD"
	WinFirstValue WindowFunc = "FIRST_VALUE"
	WinLastValue  WindowFunc = "LAST_VALUE"
)

// WindowExpr represents a window function invocation inside Project items (evaluated over input rows).
type WindowExpr struct {
	Func        WindowFunc
	Arg         Expr  // nil for ROW_NUMBER/RANK/DENSE_RANK/COUNT(*)
	Offset      int64 // LAG/LEAD, including explicit 0 (frontend defaults to 1)
	Default     Expr  // evaluated at the current row only when no target exists
	Star        bool
	Distinct    bool
	PartitionBy []Expr
	OrderBy     []OrderKey
	Frame       *WindowFrame // nil means SQL default frame
	Type        schema.DataType
}

func (*WindowExpr) isExpr()                     {}
func (w *WindowExpr) ExprType() schema.DataType { return w.Type }

// Aggregate represents GROUP BY (GroupBy non-empty) or ungrouped global aggregation (GroupBy empty)
// with optional HAVING predicate and output projections (GroupBy(Q, E, L, phi) in VeriEQL Fig. 4).
type Aggregate struct {
	Input    Query
	GroupBy  []Expr        // empty for global aggregation (SELECT COUNT(*) FROM t)
	Having   Expr          // optional HAVING predicate (evaluated over group)
	Items    []ProjectItem // output projection expressions (may contain AggExprs)
	Distinct bool          // SELECT DISTINCT applied after aggregation
	Attrs    []Attr
}

func (*Aggregate) isQuery()              {}
func (a *Aggregate) OutputAttrs() []Attr { return a.Attrs }

// SetOpType identifies SQL set/bag operators.
type SetOpType string

const (
	SetUnion        SetOpType = "UNION"
	SetUnionAll     SetOpType = "UNION_ALL"
	SetIntersect    SetOpType = "INTERSECT"
	SetIntersectAll SetOpType = "INTERSECT_ALL"
	SetExcept       SetOpType = "EXCEPT"
	SetExceptAll    SetOpType = "EXCEPT_ALL"
)

// SetOp represents Q1 ⊕ Q2.
type SetOp struct {
	Op    SetOpType
	Left  Query
	Right Query
	Attrs []Attr
}

func (*SetOp) isQuery()              {}
func (s *SetOp) OutputAttrs() []Attr { return s.Attrs }

// CTE represents a single non-recursive Common Table Expression definition.
type CTE struct {
	Name  string
	Query Query
}

// With represents WITH (Q1 AS R1, ..., Qn AS Rn) Main.
type With struct {
	CTEs []CTE
	Main Query
}

func (*With) isQuery()              {}
func (w *With) OutputAttrs() []Attr { return w.Main.OutputAttrs() }

// OrderKey specifies a single ORDER BY key with direction and dialect-resolved NULL ordering.
type OrderKey struct {
	Expr       Expr
	Desc       bool
	NullsFirst bool
}

// Sort represents ORDER BY (with optional LIMIT/OFFSET applied on the sorted sequence).
type Sort struct {
	Input Query
	Keys  []OrderKey
}

func (*Sort) isQuery()              {}
func (s *Sort) OutputAttrs() []Attr { return s.Input.OutputAttrs() }

// Limit represents LIMIT count OFFSET offset (supporting constant or symbolic parameter bounds).
type Limit struct {
	Input      Query
	Count      *int64 // non-nil when LIMIT is a constant
	CountExpr  Expr   // non-nil when LIMIT is symbolic (e.g. $1 / sqlc.arg)
	Offset     int64  // used when OffsetExpr is nil
	OffsetExpr Expr   // non-nil when OFFSET is symbolic (e.g. $2 / sqlc.arg)
}

func (*Limit) isQuery()              {}
func (l *Limit) OutputAttrs() []Attr { return l.Input.OutputAttrs() }

// --- Expressions & Predicates (3-valued Kleene logic with NULL) ---

// Expr is a scalar expression or boolean predicate node.
type Expr interface {
	isExpr()
	ExprType() schema.DataType
}

// ColRef references column at Index in the current operator's input tuple,
// or in an enclosing outer query's tuple when OuterDepth > 0 (correlated subquery / LATERAL).
type ColRef struct {
	Index      int
	OuterDepth int // 0 = current scope; 1 = immediate enclosing scope; 2 = grandparent, etc.
	Table      string
	Name       string
	Type       schema.DataType
	BitWidth   int // optional integer bit width (e.g. 16/32/64)
	Unsigned   bool
	Precision  int    // optional DECIMAL/NUMERIC precision
	Scale      int    // optional DECIMAL/NUMERIC scale
	Collation  string // optional SQL collation
}

func (*ColRef) isExpr()                     {}
func (c *ColRef) ExprType() schema.DataType { return c.Type }

// ParamRef represents a universally quantified symbolic query parameter
// ($1, ?, :name, sqlc.arg(name), sqlc.narg(name)).
type ParamRef struct {
	Name      string          // canonical parameter identifier shared across Q1 and Q2
	Index     int             // 1-based positional index if applicable
	Type      schema.DataType // logical data type (inferred from context or explicit cast)
	Nullable  bool            // true unless known NOT NULL (e.g. sqlc.arg)
	IsArray   bool            // true for array parameters ($1::T[] / sqlc.slice)
	BitWidth  int
	Unsigned  bool
	Precision int
	Scale     int
	Collation string
}

func (*ParamRef) isExpr()                     {}
func (p *ParamRef) ExprType() schema.DataType { return p.Type }

// ArrayAnyExpr represents `Elem <Op> ANY($ArrayParam)` or `Elem <Op> ALL($ArrayParam)`
// (as well as `Elem [NOT] IN (sqlc.slice('name'))`), lowered to a bounded symbolic array relation.
type ArrayAnyExpr struct {
	Elem       Expr
	ArrayParam string
	ElemType   schema.DataType
	BitWidth   int
	Op         BinaryOp // BinEq, BinNeq, BinLt, BinLte, BinGt, BinGte
	All        bool     // false = ANY/SOME, true = ALL
	Nullable   bool     // whether the array parameter itself may be NULL
}

func (*ArrayAnyExpr) isExpr()                     {}
func (a *ArrayAnyExpr) ExprType() schema.DataType { return schema.TypeBool }

// ArrayCardinalityExpr represents `cardinality($ArrayParam)` or `array_length($ArrayParam, 1)`.
type ArrayCardinalityExpr struct {
	ArrayParam  string
	ElemType    schema.DataType
	BitWidth    int
	NullOnEmpty bool // true for array_length('{}', 1) -> NULL; false for cardinality('{}') -> 0
	Nullable    bool // whether the array parameter itself may be NULL
}

func (*ArrayCardinalityExpr) isExpr()                     {}
func (a *ArrayCardinalityExpr) ExprType() schema.DataType { return schema.TypeInt }

// FuncExpr represents a deterministic scalar function or operator encoded as an
// SMT uninterpreted function (e.g. LOWER, TRIM, DATE_TRUNC, LIKE, ILIKE, ||, ->>).
type FuncExpr struct {
	Name       string // canonical lowercased UF symbol name
	Args       []Expr
	Type       schema.DataType // return type
	StrictNull bool            // true => returns NULL iff any argument is NULL
}

func (*FuncExpr) isExpr()                     {}
func (f *FuncExpr) ExprType() schema.DataType { return f.Type }

// Literal represents a typed constant (INT, FLOAT, BOOL, STRING, DATE, or NULL).
type Literal struct {
	IsNull   bool
	Type     schema.DataType
	IntVal   int64
	FloatVal float64
	Exact    string // decimal spelling, or unsigned integer outside int64; takes precedence
	BoolVal  bool
	StrVal   string
}

func (*Literal) isExpr()                     {}
func (l *Literal) ExprType() schema.DataType { return l.Type }

// UnaryOp represents unary operators.
type UnaryOp string

const (
	UnaryNeg        UnaryOp = "NEG"
	UnaryNot        UnaryOp = "NOT"
	UnaryIsNull     UnaryOp = "IS_NULL"
	UnaryIsNotNull  UnaryOp = "IS_NOT_NULL"
	UnaryIsTrue     UnaryOp = "IS_TRUE"
	UnaryIsNotTrue  UnaryOp = "IS_NOT_TRUE"
	UnaryIsFalse    UnaryOp = "IS_FALSE"
	UnaryIsNotFalse UnaryOp = "IS_NOT_FALSE"
	UnaryAbs        UnaryOp = "ABS"
)

type UnaryExpr struct {
	Op   UnaryOp
	Arg  Expr
	Type schema.DataType
}

func (*UnaryExpr) isExpr()                     {}
func (u *UnaryExpr) ExprType() schema.DataType { return u.Type }

// BinaryOp represents binary arithmetic, comparison, and boolean operators.
type BinaryOp string

const (
	BinAdd    BinaryOp = "+"
	BinSub    BinaryOp = "-"
	BinMul    BinaryOp = "*"
	BinDiv    BinaryOp = "/"   // dialect-aware division
	BinIntDiv BinaryOp = "DIV" // explicit integer division (MySQL DIV)
	BinMod    BinaryOp = "%"

	BinEq             BinaryOp = "="
	BinNeq            BinaryOp = "<>"
	BinNullSafeEq     BinaryOp = "<=>" // MySQL <=> / Postgres IS NOT DISTINCT FROM
	BinIsDistinctFrom BinaryOp = "IS_DISTINCT_FROM"
	BinLt             BinaryOp = "<"
	BinLte            BinaryOp = "<="
	BinGt             BinaryOp = ">"
	BinGte            BinaryOp = ">="

	BinAnd BinaryOp = "AND"
	BinOr  BinaryOp = "OR"
)

type BinaryExpr struct {
	Op    BinaryOp
	Left  Expr
	Right Expr
	Type  schema.DataType
}

func (*BinaryExpr) isExpr()                     {}
func (b *BinaryExpr) ExprType() schema.DataType { return b.Type }

// CaseWhen is a single WHEN cond THEN result branch.
type CaseWhen struct {
	Cond   Expr
	Result Expr
}

// CaseExpr represents searched CASE WHEN ... THEN ... ELSE ... END (simple CASE is lowered to searched CASE).
type CaseExpr struct {
	Whens []CaseWhen
	Else  Expr // nil means ELSE NULL
	Type  schema.DataType
}

func (*CaseExpr) isExpr()                     {}
func (c *CaseExpr) ExprType() schema.DataType { return c.Type }

// CoalesceExpr represents COALESCE(e1, e2, ...) / IFNULL(e1, e2).
type CoalesceExpr struct {
	Args []Expr
	Type schema.DataType
}

func (*CoalesceExpr) isExpr()                     {}
func (c *CoalesceExpr) ExprType() schema.DataType { return c.Type }

// NullIfExpr represents NULLIF(a, b) => CASE WHEN a = b THEN NULL ELSE a END.
type NullIfExpr struct {
	Left  Expr
	Right Expr
	Type  schema.DataType
}

func (*NullIfExpr) isExpr()                     {}
func (n *NullIfExpr) ExprType() schema.DataType { return n.Type }

// CastExpr represents CAST(arg AS TargetType) with optional numeric precision/scale/bitwidth.
type CastExpr struct {
	Arg        Expr
	TargetType schema.DataType
	BitWidth   int
	Unsigned   bool
	Precision  int
	Scale      int
}

func (*CastExpr) isExpr()                     {}
func (c *CastExpr) ExprType() schema.DataType { return c.TargetType }

// RoundExpr represents ROUND(arg [, scale]) using half-away-from-zero semantics.
type RoundExpr struct {
	Arg   Expr
	Scale int
	Type  schema.DataType
}

func (*RoundExpr) isExpr()                     {}
func (r *RoundExpr) ExprType() schema.DataType { return r.Type }

// InListExpr represents `Expr [NOT] IN (List...)`.
type InListExpr struct {
	Expr Expr
	List []Expr
	Not  bool
}

func (*InListExpr) isExpr()                   {}
func (*InListExpr) ExprType() schema.DataType { return schema.TypeBool }

// InSubqueryExpr represents a scalar or row comparison against a subquery.
// IN is equality ANY, NOT IN negates the complete three-valued result.
type InSubqueryExpr struct {
	Exprs    []Expr // supports single column or row-value tuple (a, b) IN (SELECT x, y ...)
	Subquery Query
	Op       BinaryOp // defaults to equality for IN
	All      bool     // ALL, rather than ANY/SOME
	Single   bool     // single-row comparison: empty RHS yields UNKNOWN
	Not      bool
}

func (*InSubqueryExpr) isExpr()                   {}
func (*InSubqueryExpr) ExprType() schema.DataType { return schema.TypeBool }

// ExistsExpr represents `[NOT] EXISTS (Subquery)` (uncorrelated).
type ExistsExpr struct {
	Subquery Query
	Not      bool
}

func (*ExistsExpr) isExpr()                   {}
func (*ExistsExpr) ExprType() schema.DataType { return schema.TypeBool }

// ScalarSubqueryExpr represents an uncorrelated scalar subquery `(SELECT ...)` returning 1 col, <=1 row.
type ScalarSubqueryExpr struct {
	Subquery Query
	Type     schema.DataType
}

func (*ScalarSubqueryExpr) isExpr()                     {}
func (s *ScalarSubqueryExpr) ExprType() schema.DataType { return s.Type }

// AggFunc enumerates supported aggregate functions.
type AggFunc string

const (
	AggCount   AggFunc = "COUNT"
	AggSum     AggFunc = "SUM"
	AggAvg     AggFunc = "AVG"
	AggMin     AggFunc = "MIN"
	AggMax     AggFunc = "MAX"
	AggBoolAnd AggFunc = "BOOL_AND"
	AggBoolOr  AggFunc = "BOOL_OR"
)

// AggExpr represents an aggregate function invocation inside Aggregate.Items or Aggregate.Having.
type AggExpr struct {
	Func     AggFunc
	Arg      Expr // nil for COUNT(*)
	Star     bool
	Distinct bool
	Type     schema.DataType
	OrderBy  []OrderKey
	Filter   Expr // exclude rows, including for aggregates which retain NULLs
}

func (*AggExpr) isExpr()                     {}
func (a *AggExpr) ExprType() schema.DataType { return a.Type }

// HasTopLevelOrder reports whether the outermost query specifies an ORDER BY
// (directly or directly beneath a top-level LIMIT/WITH/hidden-column Project).
func HasTopLevelOrder(q Query) bool {
	switch n := q.(type) {
	case *With:
		return HasTopLevelOrder(n.Main)
	case *Project:
		if !n.Distinct {
			return HasTopLevelOrder(n.Input)
		}
		return false
	case *Sort:
		return true
	case *Limit:
		return HasTopLevelOrder(n.Input)
	default:
		return false
	}
}

// HasTopLevelLimit reports whether the outermost query applies LIMIT/OFFSET.
func HasTopLevelLimit(q Query) bool {
	switch n := q.(type) {
	case *With:
		return HasTopLevelLimit(n.Main)
	case *Project:
		if !n.Distinct {
			return HasTopLevelLimit(n.Input)
		}
		return false
	case *Limit:
		return true
	default:
		return false
	}
}

// CanonicalString renders a deterministic structural representation of a query IR
// (ignoring aliases/whitespace/formatting) for fast-path equivalence detection.
func CanonicalString(q Query) string {
	var b strings.Builder
	writeQuery(&b, q)
	return b.String()
}

func writeQuery(b *strings.Builder, q Query) {
	if q == nil {
		b.WriteString("nil")
		return
	}
	switch n := q.(type) {
	case *Scan:
		fmt.Fprintf(b, "Scan(%q)", n.Table)
	case *ArrayScan:
		fmt.Fprintf(b, "ArrayScan(ord=%t", n.Ordinality)
		for i, input := range n.Inputs {
			fmt.Fprintf(b, ",%s:%d[", n.Attrs[i].Type, n.Attrs[i].BitWidth)
			if input.Param != nil {
				b.WriteString("array=")
				writeExpr(b, input.Param)
			}
			for _, elem := range input.Elements {
				writeExpr(b, elem)
				b.WriteString(";")
			}
			b.WriteString("]")
		}
		b.WriteString(")")
	case *Values:
		b.WriteString("Values(")
		for i, row := range n.Rows {
			if i > 0 {
				b.WriteString(",")
			}
			b.WriteString("[")
			for j, e := range row {
				if j > 0 {
					b.WriteString(",")
				}
				writeExpr(b, e)
			}
			b.WriteString("]")
		}
		b.WriteString(")")
	case *Filter:
		b.WriteString("Filter(")
		writeQuery(b, n.Input)
		b.WriteString(",")
		writeExpr(b, n.Pred)
		b.WriteString(")")
	case *Project:
		if n.Distinct {
			b.WriteString("ProjDistinct(")
		} else {
			b.WriteString("Proj(")
		}
		writeQuery(b, n.Input)
		b.WriteString(",[")
		for i, it := range n.Items {
			if i > 0 {
				b.WriteString(",")
			}
			writeExpr(b, it.Expr)
		}
		b.WriteString("])")
	case *Rename:
		// Renaming does not change relational tuples, only names; emit inner query.
		writeQuery(b, n.Input)
	case *Join:
		if n.Lateral {
			fmt.Fprintf(b, "LateralJoin(%s,", n.Type)
		} else {
			fmt.Fprintf(b, "Join(%s,", n.Type)
		}
		writeQuery(b, n.Left)
		b.WriteString(",")
		writeQuery(b, n.Right)
		if n.On != nil {
			b.WriteString(",")
			writeExpr(b, n.On)
		}
		b.WriteString(")")
	case *Aggregate:
		if n.Distinct {
			b.WriteString("AggDistinct(")
		} else {
			b.WriteString("Agg(")
		}
		writeQuery(b, n.Input)
		b.WriteString(",gb=[")
		for i, g := range n.GroupBy {
			if i > 0 {
				b.WriteString(",")
			}
			writeExpr(b, g)
		}
		b.WriteString("],hav=")
		writeExpr(b, n.Having)
		b.WriteString(",out=[")
		for i, it := range n.Items {
			if i > 0 {
				b.WriteString(",")
			}
			writeExpr(b, it.Expr)
		}
		b.WriteString("])")
	case *SetOp:
		fmt.Fprintf(b, "SetOp(%s,", n.Op)
		writeQuery(b, n.Left)
		b.WriteString(",")
		writeQuery(b, n.Right)
		b.WriteString(")")
	case *With:
		b.WriteString("With([")
		for i, c := range n.CTEs {
			if i > 0 {
				b.WriteString(",")
			}
			fmt.Fprintf(b, "%q=", c.Name)
			writeQuery(b, c.Query)
		}
		b.WriteString("],")
		writeQuery(b, n.Main)
		b.WriteString(")")
	case *Sort:
		b.WriteString("Sort(")
		writeQuery(b, n.Input)
		b.WriteString(",[")
		for i, k := range n.Keys {
			if i > 0 {
				b.WriteString(",")
			}
			writeExpr(b, k.Expr)
			fmt.Fprintf(b, ":%v:%v", k.Desc, k.NullsFirst)
		}
		b.WriteString("])")
	case *Limit:
		b.WriteString("Limit(")
		writeQuery(b, n.Input)
		if n.CountExpr != nil {
			b.WriteString(",ce=")
			writeExpr(b, n.CountExpr)
		} else if n.Count != nil {
			fmt.Fprintf(b, ",c=%d", *n.Count)
		} else {
			b.WriteString(",c=nil")
		}
		if n.OffsetExpr != nil {
			b.WriteString(",oe=")
			writeExpr(b, n.OffsetExpr)
			b.WriteString(")")
		} else {
			fmt.Fprintf(b, ",o=%d)", n.Offset)
		}
	}
}

func writeExpr(b *strings.Builder, e Expr) {
	if e == nil {
		b.WriteString("nil")
		return
	}
	switch n := e.(type) {
	case *ColRef:
		if n.OuterDepth > 0 {
			fmt.Fprintf(b, "^%d$%d", n.OuterDepth, n.Index)
		} else {
			fmt.Fprintf(b, "$%d", n.Index)
		}
	case *ParamRef:
		fmt.Fprintf(b, "PARAM(%q:%s:%v:%v:%d:%d:%d:%q:%v)", n.Name, n.Type, n.Nullable, n.IsArray, n.BitWidth, n.Precision, n.Scale, n.Collation, n.Unsigned)
	case *ArrayAnyExpr:
		quant := "ANY"
		if n.All {
			quant = "ALL"
		}
		fmt.Fprintf(b, "%s_%s(", n.Op, quant)
		writeExpr(b, n.Elem)
		fmt.Fprintf(b, ",%q:%s:%v:%d)", n.ArrayParam, n.ElemType, n.Nullable, n.BitWidth)
	case *ArrayCardinalityExpr:
		fmt.Fprintf(b, "ARR_CARD(%q:%s:%v:%d,nullEmpty=%v)", n.ArrayParam, n.ElemType, n.Nullable, n.BitWidth, n.NullOnEmpty)
	case *FuncExpr:
		fmt.Fprintf(b, "UF_%q(", n.Name)
		for i, a := range n.Args {
			if i > 0 {
				b.WriteString(",")
			}
			writeExpr(b, a)
		}
		fmt.Fprintf(b, ":%s:%v)", n.Type, n.StrictNull)
	case *Literal:
		fmt.Fprintf(b, "L(%s:", n.Type)
		if n.IsNull {
			b.WriteString("NULL)")
			return
		}
		switch {
		case n.Exact != "":
			fmt.Fprintf(b, "exact=%q", n.Exact)
		case n.Type == schema.TypeInt:
			fmt.Fprintf(b, "%d", n.IntVal)
		case n.Type == schema.TypeFloat:
			fmt.Fprintf(b, "%g", n.FloatVal)
		case n.Type == schema.TypeBool:
			fmt.Fprintf(b, "%v", n.BoolVal)
		default:
			fmt.Fprintf(b, "%q", n.StrVal)
		}
		b.WriteByte(')')
	case *UnaryExpr:
		fmt.Fprintf(b, "%s(", n.Op)
		writeExpr(b, n.Arg)
		b.WriteString(")")
	case *BinaryExpr:
		fmt.Fprintf(b, "(%s ", n.Op)
		writeExpr(b, n.Left)
		b.WriteString(" ")
		writeExpr(b, n.Right)
		b.WriteString(")")
	case *CaseExpr:
		b.WriteString("CASE(")
		for i, w := range n.Whens {
			if i > 0 {
				b.WriteString(",")
			}
			writeExpr(b, w.Cond)
			b.WriteString("->")
			writeExpr(b, w.Result)
		}
		b.WriteString(",ELSE:")
		writeExpr(b, n.Else)
		b.WriteString(")")
	case *CoalesceExpr:
		b.WriteString("COALESCE(")
		for i, a := range n.Args {
			if i > 0 {
				b.WriteString(",")
			}
			writeExpr(b, a)
		}
		b.WriteString(")")
	case *NullIfExpr:
		b.WriteString("NULLIF(")
		writeExpr(b, n.Left)
		b.WriteString(",")
		writeExpr(b, n.Right)
		b.WriteString(")")
	case *CastExpr:
		fmt.Fprintf(b, "CAST(")
		writeExpr(b, n.Arg)
		fmt.Fprintf(b, ",%s:%d:%v:%d:%d)", n.TargetType, n.BitWidth, n.Unsigned, n.Precision, n.Scale)
	case *RoundExpr:
		fmt.Fprintf(b, "ROUND(")
		writeExpr(b, n.Arg)
		fmt.Fprintf(b, ",%d)", n.Scale)
	case *WindowExpr:
		fmt.Fprintf(b, "WIN(%s,dist=%v,star=%v,", n.Func, n.Distinct, n.Star)
		writeExpr(b, n.Arg)
		if n.Func == WinLag || n.Func == WinLead {
			fmt.Fprintf(b, ",offset=%d,default=", n.Offset)
			writeExpr(b, n.Default)
		}
		b.WriteString(",part=[")
		for i, p := range n.PartitionBy {
			if i > 0 {
				b.WriteString(",")
			}
			writeExpr(b, p)
		}
		b.WriteString("],ord=[")
		for i, k := range n.OrderBy {
			if i > 0 {
				b.WriteString(",")
			}
			writeExpr(b, k.Expr)
			fmt.Fprintf(b, ":%v:%v", k.Desc, k.NullsFirst)
		}
		b.WriteString("]")
		if n.Frame != nil {
			fmt.Fprintf(b, ",frame=%s:%s:%d:%s:%d", n.Frame.Mode, n.Frame.Start.Kind, n.Frame.Start.Offset, n.Frame.End.Kind, n.Frame.End.Offset)
		}
		b.WriteString(")")
	case *InListExpr:
		if n.Not {
			b.WriteString("NOT_IN(")
		} else {
			b.WriteString("IN(")
		}
		writeExpr(b, n.Expr)
		b.WriteString(",[")
		for i, item := range n.List {
			if i > 0 {
				b.WriteString(",")
			}
			writeExpr(b, item)
		}
		b.WriteString("])")
	case *InSubqueryExpr:
		fmt.Fprintf(b, "SUBCMP(%q,all=%t,single=%t,not=%t,", n.Op, n.All, n.Single, n.Not)
		for i, ex := range n.Exprs {
			if i > 0 {
				b.WriteString(",")
			}
			writeExpr(b, ex)
		}
		b.WriteString(",")
		writeQuery(b, n.Subquery)
		b.WriteString(")")
	case *ExistsExpr:
		if n.Not {
			b.WriteString("NOT_EXISTS(")
		} else {
			b.WriteString("EXISTS(")
		}
		writeQuery(b, n.Subquery)
		b.WriteString(")")
	case *ScalarSubqueryExpr:
		b.WriteString("SCALAR_Q(")
		writeQuery(b, n.Subquery)
		b.WriteString(")")
	case *AggExpr:
		fmt.Fprintf(b, "%s(", n.Func)
		if n.Distinct {
			b.WriteString("DISTINCT ")
		}
		if n.Star {
			b.WriteString("*")
		} else {
			writeExpr(b, n.Arg)
		}
		for _, key := range n.OrderBy {
			b.WriteString(",order=")
			writeExpr(b, key.Expr)
			fmt.Fprintf(b, ":%v:%v", key.Desc, key.NullsFirst)
		}
		if n.Filter != nil {
			b.WriteString(",filter=")
			writeExpr(b, n.Filter)
		}
		b.WriteString(")")
	}
}
