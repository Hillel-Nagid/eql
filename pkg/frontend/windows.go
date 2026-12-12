package frontend

import (
	"fmt"
	"math"

	pg_query "github.com/pganalyze/pg_query_go/v18"
	"github.com/pingcap/tidb/pkg/parser/ast"

	"eql/pkg/ir"
	"eql/pkg/schema"
)

// A direct OVER name can use a framed window. An inherited specification
// (including OVER (name)) cannot copy a frame or replace an existing order.
func (l *pgLowerer) resolveWindow(w *pg_query.WindowDef, definition bool) *pg_query.WindowDef {
	ref := w.GetRefname()
	direct := !definition && w.GetName() != ""
	if direct {
		ref = w.GetName()
	}
	if ref == "" {
		return w
	}
	base := l.namedWindows[ref]
	if base == nil {
		l.addBlocking(CodeSyntaxError, CategorySchema, "WINDOW", fmt.Sprintf("unknown named window %q", ref), "")
		return nil
	}
	if direct {
		return base
	}
	if len(w.GetPartitionClause()) > 0 || len(w.GetOrderClause()) > 0 && len(base.GetOrderClause()) > 0 || base.GetFrameOptions()&pgFrameNonDefault != 0 {
		l.addBlocking(CodeWindowFunction, CategorySchema, "WINDOW", fmt.Sprintf("cannot override or copy framed window %q", ref), "")
		return nil
	}
	order := w.GetOrderClause()
	if len(order) == 0 {
		order = base.GetOrderClause()
	}
	return &pg_query.WindowDef{
		PartitionClause: base.GetPartitionClause(), OrderClause: order,
		FrameOptions: w.GetFrameOptions(), StartOffset: w.GetStartOffset(), EndOffset: w.GetEndOffset(),
	}
}

func (l *mysqlLowerer) resolveWindow(w *ast.WindowSpec) *ast.WindowSpec {
	ref := w.Ref.L
	if w.OnlyAlias {
		ref = w.Name.L
	}
	if ref == "" {
		return w
	}
	base := l.namedWindows[ref]
	if base == nil {
		l.addBlocking(CodeSyntaxError, CategorySchema, "WINDOW", fmt.Sprintf("unknown or circular named window %q", ref), "")
		return nil
	}
	// MySQL permits forward references. Remove a definition while resolving
	// its parent chain, then cache the flattened result for subsequent uses.
	if base.Ref.L != "" {
		delete(l.namedWindows, ref)
		base = l.resolveWindow(base)
		if base == nil {
			return nil
		}
		l.namedWindows[ref] = base
	}
	if w.OnlyAlias {
		return base
	}
	if w.PartitionBy != nil || w.OrderBy != nil && base.OrderBy != nil || base.Frame != nil {
		l.addBlocking(CodeWindowFunction, CategorySchema, "WINDOW", fmt.Sprintf("cannot override or copy framed window %q", ref), "")
		return nil
	}
	order := w.OrderBy
	if order == nil {
		order = base.OrderBy
	}
	return &ast.WindowSpec{PartitionBy: base.PartitionBy, OrderBy: order, Frame: w.Frame}
}

func navigationArgs(fn string, argc int, arg func(int) ir.Expr, offset func() (int64, bool), profile *QueryProfile) (*ir.WindowExpr, error) {
	w := &ir.WindowExpr{Func: ir.WindowFunc(fn)}
	if w.Func == ir.WinLag || w.Func == ir.WinLead {
		if argc < 1 || argc > 3 {
			return nil, fmt.Errorf("%s requires between one and three arguments", fn)
		}
		w.Offset = 1
		if argc >= 2 {
			var ok bool
			w.Offset, ok = offset()
			if !ok || w.Offset < 0 || w.Offset >= math.MaxInt64-1 {
				return nil, fmt.Errorf("%s offset must be a non-negative integer constant", fn)
			}
		}
		profile.MaxWindowThreshold = max(profile.MaxWindowThreshold, w.Offset)
	} else if argc != 1 {
		return nil, fmt.Errorf("%s requires exactly one argument", fn)
	}
	w.Arg = arg(0)
	if w.Arg == nil {
		return nil, nil // lowerExpr already diagnosed the error
	}
	w.Type = w.Arg.ExprType()
	if argc == 3 {
		w.Default = arg(2)
		if w.Default == nil {
			return nil, nil
		}
		if dt := w.Default.ExprType(); dt != w.Type && dt != schema.TypeUnknown {
			if w.Type == schema.TypeUnknown {
				w.Type = dt
			} else if w.Type == schema.TypeFloat && dt == schema.TypeInt || dt == schema.TypeFloat && w.Type == schema.TypeInt {
				w.Type = schema.TypeFloat
			} else {
				return nil, fmt.Errorf("%s value and default must have compatible types", fn)
			}
		}
	}
	for _, ex := range []ir.Expr{w.Arg, w.Default} {
		if lit, ok := ex.(*ir.Literal); ok && lit.IsNull && lit.Type == schema.TypeUnknown {
			lit.Type = w.Type
		}
	}
	return w, nil
}

func windowTiesIssue(queryID, fn string) Issue {
	return Issue{
		Query: queryID, Code: CodeWindowTiesCaveat, Category: CategoryLimitation, Severity: SeverityCaveat,
		Feature: fn, Message: fn + " uses input order to break ties; the database may choose a different row",
		Hint: "include a unique key in ORDER BY for deterministic results",
	}
}
