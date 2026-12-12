package smt

import (
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"
)

// Sort is an SMT-LIB2 sort.
type Sort string

const (
	SortBool Sort = "Bool"
	SortInt  Sort = "Int"
	SortReal Sort = "Real"
)

// Term is an immutable SMT-LIB2 expression with its known sort.
type Term struct {
	Raw  string
	Sort Sort
}

var (
	True  = Term{Raw: "true", Sort: SortBool}
	False = Term{Raw: "false", Sort: SortBool}
	Zero  = Term{Raw: "0", Sort: SortInt}
	One   = Term{Raw: "1", Sort: SortInt}
)

func BoolLit(b bool) Term {
	if b {
		return True
	}
	return False
}

func IntLit(v int64) Term {
	if v < 0 {
		// Handle math.MinInt64 safely without int64 negation overflow.
		if v == math.MinInt64 {
			return Term{Raw: "(- 9223372036854775808)", Sort: SortInt}
		}
		return Term{Raw: fmt.Sprintf("(- %d)", -v), Sort: SortInt}
	}
	return Term{Raw: strconv.FormatInt(v, 10), Sort: SortInt}
}

func BigIntLit(v *big.Int) Term {
	if v == nil {
		return Zero
	}
	if v.Sign() < 0 {
		abs := new(big.Int).Abs(v)
		return Term{Raw: "(- " + abs.String() + ")", Sort: SortInt}
	}
	return Term{Raw: v.String(), Sort: SortInt}
}

// exactNumber parses before rendering: never splice SQL or a decoded model into SMT.
func exactNumber(text string, sort Sort) (Term, bool) {
	if sort == SortInt {
		v, ok := new(big.Int).SetString(text, 10)
		return BigIntLit(v), ok
	}
	v, ok := new(big.Rat).SetString(text)
	if !ok {
		return Term{}, false
	}
	if v.IsInt() {
		return ToReal(BigIntLit(v.Num())), true
	}
	return Term{Raw: "(/ " + BigIntLit(v.Num()).Raw + " " + v.Denom().String() + ")", Sort: SortReal}, true
}

func Pow10BigInt(n int) *big.Int {
	if n <= 0 {
		return big.NewInt(1)
	}
	return new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(n)), nil)
}

func Pow10RealTerm(n int) Term {
	if n <= 0 {
		return RealLit(1)
	}
	return Term{Raw: Pow10BigInt(n).String() + ".0", Sort: SortReal}
}

func RealLit(v float64) Term {
	if math.IsNaN(v) || math.IsInf(v, 0) {
		return Term{Raw: "0.0", Sort: SortReal}
	}
	neg := v < 0
	if neg {
		v = -v
	}
	s := strconv.FormatFloat(v, 'f', -1, 64)
	if !strings.Contains(s, ".") {
		s += ".0"
	}
	if neg {
		return Term{Raw: fmt.Sprintf("(- %s)", s), Sort: SortReal}
	}
	return Term{Raw: s, Sort: SortReal}
}

func Var(name string, s Sort) Term {
	return Term{Raw: name, Sort: s}
}

func Not(a Term) Term {
	if a.Raw == "true" {
		return False
	}
	if a.Raw == "false" {
		return True
	}
	return Term{Raw: "(not " + a.Raw + ")", Sort: SortBool}
}

func And(terms ...Term) Term {
	var filtered []string
	for _, t := range terms {
		if t.Raw == "false" {
			return False
		}
		if t.Raw == "true" || t.Raw == "" {
			continue
		}
		filtered = append(filtered, t.Raw)
	}
	if len(filtered) == 0 {
		return True
	}
	if len(filtered) == 1 {
		return Term{Raw: filtered[0], Sort: SortBool}
	}
	return Term{Raw: "(and " + strings.Join(filtered, " ") + ")", Sort: SortBool}
}

func Or(terms ...Term) Term {
	var filtered []string
	for _, t := range terms {
		if t.Raw == "true" {
			return True
		}
		if t.Raw == "false" || t.Raw == "" {
			continue
		}
		filtered = append(filtered, t.Raw)
	}
	if len(filtered) == 0 {
		return False
	}
	if len(filtered) == 1 {
		return Term{Raw: filtered[0], Sort: SortBool}
	}
	return Term{Raw: "(or " + strings.Join(filtered, " ") + ")", Sort: SortBool}
}

func Implies(a, b Term) Term {
	if a.Raw == "false" || b.Raw == "true" {
		return True
	}
	if a.Raw == "true" {
		return b
	}
	if b.Raw == "false" {
		return Not(a)
	}
	return Term{Raw: "(=> " + a.Raw + " " + b.Raw + ")", Sort: SortBool}
}

func Ite(cond, thenT, elseT Term) Term {
	if cond.Raw == "true" {
		return thenT
	}
	if cond.Raw == "false" {
		return elseT
	}
	if thenT.Raw == elseT.Raw && thenT.Sort == elseT.Sort {
		return thenT
	}
	thenT, elseT = unifyNumericSorts(thenT, elseT)
	return Term{Raw: "(ite " + cond.Raw + " " + thenT.Raw + " " + elseT.Raw + ")", Sort: thenT.Sort}
}

func Eq(a, b Term) Term {
	if a.Raw == b.Raw && a.Sort == b.Sort {
		return True
	}
	a, b = unifyNumericSorts(a, b)
	return Term{Raw: "(= " + a.Raw + " " + b.Raw + ")", Sort: SortBool}
}

func Neq(a, b Term) Term {
	return Not(Eq(a, b))
}

func Lt(a, b Term) Term {
	a, b = unifyNumericSorts(a, b)
	return Term{Raw: "(< " + a.Raw + " " + b.Raw + ")", Sort: SortBool}
}

func Lte(a, b Term) Term {
	a, b = unifyNumericSorts(a, b)
	return Term{Raw: "(<= " + a.Raw + " " + b.Raw + ")", Sort: SortBool}
}

func Gt(a, b Term) Term {
	a, b = unifyNumericSorts(a, b)
	return Term{Raw: "(> " + a.Raw + " " + b.Raw + ")", Sort: SortBool}
}

func Gte(a, b Term) Term {
	a, b = unifyNumericSorts(a, b)
	return Term{Raw: "(>= " + a.Raw + " " + b.Raw + ")", Sort: SortBool}
}

func Add(terms ...Term) Term {
	if len(terms) == 0 {
		return Zero
	}
	sort := SortInt
	for _, t := range terms {
		if t.Sort == SortReal {
			sort = SortReal
			break
		}
	}
	var parts []string
	for _, t := range terms {
		if t.Raw == "0" || t.Raw == "0.0" {
			continue
		}
		if sort == SortReal && t.Sort == SortInt {
			t = ToReal(t)
		}
		parts = append(parts, t.Raw)
	}
	if len(parts) == 0 {
		if sort == SortReal {
			return RealLit(0)
		}
		return Zero
	}
	if len(parts) == 1 {
		return Term{Raw: parts[0], Sort: sort}
	}
	return Term{Raw: "(+ " + strings.Join(parts, " ") + ")", Sort: sort}
}

func Sub(a, b Term) Term {
	a, b = unifyNumericSorts(a, b)
	return Term{Raw: "(- " + a.Raw + " " + b.Raw + ")", Sort: a.Sort}
}

func Neg(a Term) Term {
	if a.Raw == "0" || a.Raw == "0.0" {
		return a
	}
	return Term{Raw: "(- " + a.Raw + ")", Sort: a.Sort}
}

func Mul(a, b Term) Term {
	a, b = unifyNumericSorts(a, b)
	if a.Raw == "0" || b.Raw == "0" {
		return Zero
	}
	if a.Raw == "0.0" || b.Raw == "0.0" {
		return RealLit(0)
	}
	if a.Raw == "1" || a.Raw == "1.0" {
		return b
	}
	if b.Raw == "1" || b.Raw == "1.0" {
		return a
	}
	return Term{Raw: "(* " + a.Raw + " " + b.Raw + ")", Sort: a.Sort}
}

// TruncIntDiv encodes SQL truncating-toward-zero integer division (PostgreSQL / MySQL DIV),
// avoiding SMT-LIB Euclidean floor-division mismatch on negative dividends.
func TruncIntDiv(a, b Term) Term {
	a = ToInt(a)
	b = ToInt(b)
	euclPos := Term{Raw: "(div " + a.Raw + " " + b.Raw + ")", Sort: SortInt}
	euclPosNeg := Neg(Term{Raw: "(div " + a.Raw + " " + Neg(b).Raw + ")", Sort: SortInt})
	euclNegPos := Neg(Term{Raw: "(div " + Neg(a).Raw + " " + b.Raw + ")", Sort: SortInt})
	euclNegNeg := Term{Raw: "(div " + Neg(a).Raw + " " + Neg(b).Raw + ")", Sort: SortInt}
	return Ite(Eq(b, Zero), Zero,
		Ite(Gte(a, Zero),
			Ite(Gt(b, Zero), euclPos, euclPosNeg),
			Ite(Gt(b, Zero), euclNegPos, euclNegNeg)))
}

// TruncIntMod encodes SQL remainder consistent with TruncIntDiv: a - b * TruncIntDiv(a, b).
func TruncIntMod(a, b Term) Term {
	a = ToInt(a)
	b = ToInt(b)
	return Ite(Eq(b, Zero), Zero, Sub(a, Mul(b, TruncIntDiv(a, b))))
}

func RealDiv(a, b Term) Term {
	a = ToReal(a)
	b = ToReal(b)
	return Ite(Eq(b, RealLit(0)), RealLit(0), Term{Raw: "(/ " + a.Raw + " " + b.Raw + ")", Sort: SortReal})
}

func Abs(a Term) Term {
	zero := Zero
	if a.Sort == SortReal {
		zero = RealLit(0)
	}
	return Ite(Lt(a, zero), Neg(a), a)
}

func ToReal(a Term) Term {
	switch a.Sort {
	case SortReal:
		return a
	case SortBool:
		return Ite(a, RealLit(1), RealLit(0))
	default:
		return Term{Raw: "(to_real " + a.Raw + ")", Sort: SortReal}
	}
}

func ToInt(a Term) Term {
	switch a.Sort {
	case SortInt:
		return a
	case SortBool:
		return Ite(a, One, Zero)
	case SortReal:
		// Truncate toward zero: positive uses to_int, negative uses -to_int(-x).
		return Ite(Gte(a, RealLit(0)),
			Term{Raw: "(to_int " + a.Raw + ")", Sort: SortInt},
			Neg(Term{Raw: "(to_int " + Neg(a).Raw + ")", Sort: SortInt}))
	default:
		return a
	}
}

func unifyNumericSorts(a, b Term) (Term, Term) {
	if a.Sort == b.Sort {
		return a, b
	}
	if a.Sort == SortReal && b.Sort == SortInt {
		return a, ToReal(b)
	}
	if a.Sort == SortInt && b.Sort == SortReal {
		return ToReal(a), b
	}
	if a.Sort == SortBool && b.Sort == SortInt {
		return ToInt(a), b
	}
	if a.Sort == SortInt && b.Sort == SortBool {
		return a, ToInt(b)
	}
	if a.Sort == SortBool && b.Sort == SortReal {
		return ToReal(a), b
	}
	if a.Sort == SortReal && b.Sort == SortBool {
		return a, ToReal(b)
	}
	return a, b
}

// Script accumulates SMT-LIB2 declarations and assertions.
type Script struct {
	decls        []string
	asserts      []string
	declaredFuns map[string]bool
	bindings     map[Term]Term
	nextID       int
}

func NewScript() *Script {
	return &Script{
		declaredFuns: make(map[string]bool),
	}
}

func (s *Script) DeclareConst(name string, sort Sort) Term {
	s.decls = append(s.decls, fmt.Sprintf("(declare-const %s %s)", name, sort))
	return Term{Raw: name, Sort: sort}
}

// DeclareFun declares an SMT-LIB2 uninterpreted function once (idempotent by name).
func (s *Script) DeclareFun(name string, argSorts []Sort, retSort Sort) {
	if s.declaredFuns[name] {
		return
	}
	s.declaredFuns[name] = true
	parts := make([]string, len(argSorts))
	for i, st := range argSorts {
		parts[i] = string(st)
	}
	s.decls = append(s.decls, fmt.Sprintf("(declare-fun %s (%s) %s)", name, strings.Join(parts, " "), retSort))
}

// ApplyFun emits an SMT-LIB2 function application `(name arg1 arg2 ...)`.
func ApplyFun(name string, retSort Sort, args ...Term) Term {
	if len(args) == 0 {
		return Term{Raw: name, Sort: retSort}
	}
	parts := make([]string, len(args))
	for i, a := range args {
		parts[i] = a.Raw
	}
	return Term{Raw: "(" + name + " " + strings.Join(parts, " ") + ")", Sort: retSort}
}

// Bind shares identical typed terms within one script. References to outer
// rows, CTEs and base columns have already been resolved to SMT symbols here.
func (s *Script) Bind(prefix string, t Term) Term {
	if len(t.Raw) <= 24 && !strings.Contains(t.Raw, " ") {
		return t
	}
	if v, ok := s.bindings[t]; ok {
		return v
	}
	s.nextID++
	name := fmt.Sprintf("%s_%d", prefix, s.nextID)
	v := s.DeclareConst(name, t.Sort)
	s.Assert(Eq(v, t))
	if s.bindings == nil {
		s.bindings = make(map[Term]Term)
	}
	s.bindings[t] = v
	return v
}

func (s *Script) Assert(cond Term) {
	if cond.Raw == "true" {
		return
	}
	s.asserts = append(s.asserts, "(assert "+cond.Raw+")")
}

// Render emits a complete SMT-LIB2 program with optional (get-value ...) queries.
func (s *Script) Render(evalVars []string) string {
	var b strings.Builder
	b.Grow(4096)
	b.WriteString("(set-option :produce-models true)\n")
	b.WriteString("(set-logic ALL)\n")
	for _, d := range s.decls {
		b.WriteString(d)
		b.WriteByte('\n')
	}
	for _, a := range s.asserts {
		b.WriteString(a)
		b.WriteByte('\n')
	}
	b.WriteString("(check-sat)\n")
	if len(evalVars) > 0 {
		b.WriteString("(get-value (")
		for i, v := range evalVars {
			if i > 0 {
				b.WriteByte(' ')
			}
			b.WriteString(v)
		}
		b.WriteString("))\n")
	}
	return b.String()
}
