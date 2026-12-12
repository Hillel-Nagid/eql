package smt

import (
	"fmt"
	"slices"
	"strings"

	"eql/pkg/dialect"
	"eql/pkg/ir"
	"eql/pkg/schema"
)

type stringCollation struct {
	name      string
	identity  bool // SQL equality is byte identity
	binary    bool // byte ordering and literal prefix matching
	pad       bool // MySQL PAD SPACE (not used by LIKE)
	foldASCII bool
}

func (e *encoder) collation(a, b SymVal) stringCollation {
	if a.json != nil || b.json != nil {
		// JSON comparisons do not inherit the session's text collation.
		// JSONB numbers may compare equal despite different text encodings.
		return stringCollation{name: "json"}
	}
	if b.ExplicitCollate && !a.ExplicitCollate || !a.ExplicitCase && b.ExplicitCase {
		a, b = b, a
	}
	name := a.Collation
	if e.req.Dialect == dialect.Postgres {
		// The database default locale is unknown. PostgreSQL's deterministic
		// default distinguishes different bytes even when the locale sorts
		// them identically. User-defined ICU collations need not do so.
		if a.ExplicitCase && !a.CaseSensitive && name == "" {
			return stringCollation{name: "citext", foldASCII: true}
		}
		switch strings.TrimPrefix(name, "pg_catalog.") {
		case "C", "POSIX", "ucs_basic":
			return stringCollation{name: name, identity: true, binary: true}
		case "", "default":
			return stringCollation{name: "default", identity: true}
		}
		return stringCollation{name: name}
	}
	name = strings.ToLower(name)
	switch name {
	case "binary", "utf8mb4_0900_bin":
		return stringCollation{name: name, identity: true, binary: true}
	case "utf8mb4_bin", "utf8_bin", "utf8mb3_bin":
		return stringCollation{name: name, binary: true, pad: true}
	case "", "utf8mb4_0900_ai_ci":
		return stringCollation{name: "utf8mb4_0900_ai_ci", foldASCII: true}
	case "utf8mb4_0900_as_ci", "utf8mb4_general_ci", "utf8mb4_unicode_ci", "utf8_general_ci":
		return stringCollation{name: name, foldASCII: true}
	}
	return stringCollation{name: name}
}

// A symbolic sort key permits any total ordering consistent with equality,
// without imposing an accidental order based on literal registration order.
func (e *encoder) stringKey(c stringCollation, id Term) Term {
	name := fmt.Sprintf("str_key_%x_%t_%t", c.name, c.identity, c.foldASCII)
	if c.binary && !c.pad {
		name = "str_key_binary"
	}
	e.stringKeys[name] = c
	e.sc.DeclareFun(name, []Sort{SortInt}, SortInt)
	key := ApplyFun(name, SortInt, ToInt(id))
	if c.identity {
		e.sc.DeclareFun(name+"_inv", []Sort{SortInt}, SortInt)
		e.sc.Assert(Eq(ApplyFun(name+"_inv", SortInt, key), ToInt(id)))
		if c.binary {
			empty := IntLit(e.internString(""))
			e.sc.Assert(Gte(key, ApplyFun(name, SortInt, empty)))
		}
	}
	return key
}

func (e *encoder) lessThan(a, b SymVal) Term {
	if a.Type != schema.TypeString && b.Type != schema.TypeString {
		return Lt(alignTemporalVals(a, b))
	}
	c := e.collation(a, b)
	return Lt(e.stringKey(c, a.Val), e.stringKey(c, b.Val))
}

var byteOrder = stringCollation{name: "bytes", identity: true, binary: true}

// All strings with a fixed prefix form exactly one half-open interval in
// byte order. The upper cut need not itself be a valid UTF-8 string.
func (e *encoder) hasPrefix(id Term, prefix string) Term {
	if prefix == "" {
		return True
	}
	x := e.stringKey(byteOrder, id)
	lo := e.stringKey(byteOrder, IntLit(e.internString(prefix)))
	next := []byte(prefix)
	for i := len(next) - 1; i >= 0; i-- {
		if next[i] != 0xff {
			next[i]++
			hi := e.stringKey(byteOrder, IntLit(e.internString(string(next[:i+1]))))
			return And(Gte(x, lo), Lt(x, hi))
		}
	}
	return Gte(x, lo)
}

const textSort Sort = "String"

// Inject just the observed IDs into SMT strings. One SMT character per
// UTF-8 byte preserves binary order and prefixes, including supplementary
// characters. Escaping every byte keeps SQL input out of the SMT grammar.
func textLiteral(s string) Term {
	var b strings.Builder
	b.WriteByte('"')
	for i := 0; i < len(s); i++ {
		fmt.Fprintf(&b, `\u{%x}`, s[i])
	}
	b.WriteByte('"')
	return Term{Raw: b.String(), Sort: textSort}
}

func (e *encoder) textBytes(id Term) Term {
	e.usedTextBytes = true
	e.sc.DeclareFun("str_bytes", []Sort{SortInt}, textSort)
	e.sc.DeclareFun("str_id", []Sort{textSort}, SortInt)
	text := ApplyFun("str_bytes", textSort, ToInt(id))
	e.sc.Assert(Eq(ApplyFun("str_id", SortInt, text), ToInt(id)))
	return text
}

func (e *encoder) emitStringAxioms() {
	for name, c := range e.stringKeys {
		if c.binary {
			// Integer ranks leave arbitrary gaps for unseen values. Only
			// constrain the order of observed constants, never their IDs.
			words := make([]string, 0, len(e.strToID))
			for s := range e.strToID {
				words = append(words, s)
			}
			compare := strings.Compare
			if c.pad {
				compare = func(a, b string) int {
					n := max(len(a), len(b))
					return strings.Compare(a+strings.Repeat(" ", n-len(a)), b+strings.Repeat(" ", n-len(b)))
				}
			}
			slices.SortFunc(words, compare)
			for i := 1; i < len(words); i++ {
				l, r := words[i-1], words[i]
				lk := ApplyFun(name, SortInt, IntLit(e.strToID[l]))
				rk := ApplyFun(name, SortInt, IntLit(e.strToID[r]))
				if compare(l, r) == 0 {
					e.sc.Assert(Eq(lk, rk))
				} else {
					e.sc.Assert(Lt(lk, rk))
				}
			}
		}
		if !c.foldASCII {
			continue
		}
		// Do not infer inequality from different lowercase spellings: an
		// accent-insensitive collation can equate additional strings.
		groups := make(map[string]Term)
		for id := int64(1); id < e.nextStr; id++ {
			s := e.idToStr[id]
			s = strings.Map(func(r rune) rune {
				if 'A' <= r && r <= 'Z' {
					return r + 'a' - 'A'
				}
				return r
			}, s)
			key := ApplyFun(name, SortInt, IntLit(id))
			if old, ok := groups[s]; ok {
				e.sc.Assert(Eq(key, old))
			}
			groups[s] = key
		}
	}
	if e.usedTextBytes {
		for id := int64(1); id < e.nextStr; id++ {
			e.sc.Assert(Eq(e.textBytes(IntLit(id)), textLiteral(e.idToStr[id])))
		}
	}
}

func (e *encoder) textFunction(fn *ir.FuncExpr, args []SymVal) (SymVal, bool) {
	if coll, ok := strings.CutPrefix(fn.Name, "collate:"); ok && len(args) == 1 {
		v := args[0]
		v.Collation = coll
		v.CaseSensitive = schema.IsCollationCaseSensitive(e.req.Dialect, "", coll)
		v.ExplicitCase, v.ExplicitCollate = true, true
		return v, true
	}
	if len(args) != 2 || len(fn.Args) != 2 || !slices.Contains([]string{"like", "starts_with"}, fn.Name) {
		return SymVal{}, false
	}
	a, b := args[0], args[1]
	out := SymVal{Type: schema.TypeBool, IsNull: Or(a.IsNull, b.IsNull)}
	if fn.Name == "starts_with" && e.req.Dialect == dialect.Postgres {
		if lit, ok := fn.Args[1].(*ir.Literal); ok && lit.Type == schema.TypeString {
			out.Val = e.hasPrefix(a.Val, lit.StrVal)
		} else {
			out.Val = ApplyFun("str.prefixof", SortBool, e.textBytes(b.Val), e.textBytes(a.Val))
		}
		return out, true
	}
	lit, ok := fn.Args[1].(*ir.Literal)
	if !ok || lit.Type != schema.TypeString || lit.IsNull || fn.Name != "like" {
		return SymVal{}, false
	}
	if lit.StrVal == "%" {
		out.Val = True
		return out, true
	}
	c := e.collation(a, b)
	if !c.binary && !(e.req.Dialect == dialect.Postgres && c.identity) {
		return SymVal{}, false
	}
	prefix, wildcard := strings.CutSuffix(lit.StrVal, "%")
	if strings.ContainsAny(prefix, `\%_`) {
		return SymVal{}, false
	}
	if wildcard {
		out.Val = e.hasPrefix(a.Val, prefix)
	} else {
		out.Val = Eq(a.Val, b.Val)
	}
	return out, true
}
