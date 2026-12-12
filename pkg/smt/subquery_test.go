package smt

import (
	"testing"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

func TestClosedSubqueryReusesRowsButNotCallerGuards(t *testing.T) {
	e := newEncoder(VerifyRequest{})
	v := &ir.Values{Rows: [][]ir.Expr{{&ir.Literal{Type: schema.TypeInt, IntVal: 1}}}, Attrs: []ir.Attr{{Type: schema.TypeInt}}}
	q := &ir.Filter{Input: v, Pred: &ir.Literal{Type: schema.TypeBool}}
	e.active = False
	first, err := e.evalSubquery(q, SymTuple{})
	if err != nil {
		t.Fatal(err)
	}
	e.active = True
	second, err := e.evalSubquery(q, SymTuple{})
	if err != nil || first != second || len(e.trace.rejected) != 2 ||
		e.trace.rejected[0].inputDel != "true" || e.trace.rejected[1].inputDel != "false" {
		t.Fatalf("expected shared relation with independent rejection guards: %v %+v", err, e.trace.rejected)
	}

	correlated := &ir.Values{Rows: [][]ir.Expr{{&ir.ColRef{Type: schema.TypeInt, OuterDepth: 1}}}, Attrs: v.Attrs}
	for _, value := range []Term{Zero, One} {
		got, err := e.evalSubquery(correlated, SymTuple{Cols: []SymVal{{Val: value, Type: schema.TypeInt, IsNull: False}}})
		if err != nil || got.Rows[0].Cols[0].Val != value {
			t.Fatalf("correlated subquery did not observe outer row: %v %+v", err, got)
		}
	}
	if err := ValidateTableBounds(nil, map[string]int{"t": 1}); err == nil {
		t.Fatal("bounds without schema")
	}
}
