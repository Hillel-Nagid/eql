package checker

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"strings"
	"time"

	"eql/pkg/ir"
	"eql/pkg/schema"
	"eql/pkg/smt"
)

// Condition is a parameter-only expression. A comparison takes a typed literal
// (Value) or another parameter (Other). All/Any/Not use SQL three-valued logic.
type Condition struct {
	Param string      `json:"param,omitempty"`
	Op    string      `json:"op,omitempty"`
	Value any         `json:"value,omitempty"`
	Other string      `json:"other,omitempty"`
	All   []Condition `json:"all,omitempty"`
	Any   []Condition `json:"any,omitempty"`
	Not   *Condition  `json:"not,omitempty"`
}

func unary(op ir.UnaryOp, e ir.Expr) ir.Expr {
	return &ir.UnaryExpr{Op: op, Arg: e, Type: schema.TypeBool}
}

func comparison(op ir.BinaryOp, left, right ir.Expr) ir.Expr {
	return &ir.BinaryExpr{Op: op, Left: left, Right: right, Type: schema.TypeBool}
}

func combine(op ir.BinaryOp, exprs []ir.Expr) ir.Expr {
	if len(exprs) == 1 {
		return exprs[0]
	}
	mid := len(exprs) / 2
	return comparison(op, combine(op, exprs[:mid]), combine(op, exprs[mid:]))
}

func (c Condition) compile(d *smt.ParameterDomain) (ir.Expr, error) {
	forms := 0
	for _, present := range []bool{c.Param != "" || c.Op != "" || c.Other != "" || c.Value != nil, c.All != nil, c.Any != nil, c.Not != nil} {
		if present {
			forms++
		}
	}
	if forms != 1 {
		return nil, fmt.Errorf("condition requires exactly one of a predicate, all, any, not")
	}
	if c.Not != nil {
		expr, err := c.Not.compile(d)
		if err != nil {
			return nil, err
		}
		return unary(ir.UnaryNot, expr), nil
	}
	if c.All != nil || c.Any != nil {
		group, op := c.All, ir.BinAnd
		if c.Any != nil {
			group, op = c.Any, ir.BinOr
		}
		if len(group) == 0 {
			return nil, fmt.Errorf("condition group cannot be empty")
		}
		var exprs []ir.Expr
		for _, sub := range group {
			expr, err := sub.compile(d)
			if err != nil {
				return nil, err
			}
			exprs = append(exprs, expr)
		}
		return combine(op, exprs), nil
	}
	op := strings.ToLower(strings.TrimSpace(c.Op))
	if op == "always" && c.Param == "" && c.Value == nil && c.Other == "" {
		return &ir.Literal{Type: schema.TypeBool, BoolVal: true}, nil
	}
	p, ok := d.Inputs[paramName(c.Param)]
	if !ok {
		return nil, fmt.Errorf("unknown condition parameter %q", c.Param)
	}
	var left ir.Expr = &p.ParamRef
	if p.IsArray {
		left = &ir.ArrayCardinalityExpr{ArrayParam: p.Name, ElemType: p.Type, Nullable: p.Nullable}
	}
	switch op {
	case "is_null", "is_not_null", "not_null", "empty", "nonempty", "non_empty":
		if c.Value != nil || c.Other != "" {
			return nil, fmt.Errorf("%s takes no comparison operand", op)
		}
		switch op {
		case "is_null":
			return unary(ir.UnaryIsNull, left), nil
		case "is_not_null", "not_null":
			return unary(ir.UnaryIsNotNull, left), nil
		}
		if !p.IsArray {
			return nil, fmt.Errorf("%s requires an array", op)
		}
		cmp := ir.BinGt
		if op == "empty" {
			cmp = ir.BinEq
		}
		return comparison(cmp, left, &ir.Literal{Type: schema.TypeInt}), nil
	}
	if p.IsArray {
		if !strings.HasPrefix(op, "length_") {
			return nil, fmt.Errorf("use length_* to compare the length of %q", c.Param)
		}
		op = strings.TrimPrefix(op, "length_")
	}
	cmp, ok := map[string]ir.BinaryOp{
		"=": ir.BinEq, "eq": ir.BinEq, "!=": ir.BinNeq, "<>": ir.BinNeq, "ne": ir.BinNeq,
		"<": ir.BinLt, "lt": ir.BinLt, "<=": ir.BinLte, "lte": ir.BinLte,
		">": ir.BinGt, "gt": ir.BinGt, ">=": ir.BinGte, "gte": ir.BinGte,
	}[op]
	if !ok {
		return nil, fmt.Errorf("unsupported condition operator %q", c.Op)
	}
	tp := left.ExprType()
	if cmp != ir.BinEq && cmp != ir.BinNeq && (tp == schema.TypeString || tp == schema.TypeBool) {
		return nil, fmt.Errorf("ordering is not supported for %s parameters", tp)
	}
	if (c.Other == "") == (c.Value == nil) {
		return nil, fmt.Errorf("%s: supply exactly one of value or other", c.Op)
	}
	if c.Other != "" {
		other, ok := d.Inputs[paramName(c.Other)]
		if !ok || other.IsArray || other.Type != tp {
			return nil, fmt.Errorf("expected a %s parameter for other operand %q", tp, c.Other)
		}
		return comparison(cmp, left, &other.ParamRef), nil
	}
	lit, err := parameterLiteral(tp, c.Value)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", c.Param, err)
	}
	return comparison(cmp, left, lit), nil
}

func parameterLiteral(tp schema.DataType, value any) (*ir.Literal, error) {
	lit := &ir.Literal{Type: tp}
	switch v := value.(type) {
	case bool:
		if tp == schema.TypeBool {
			lit.BoolVal = v
			return lit, nil
		}
	case string:
		if tp == schema.TypeString {
			lit.StrVal = v
			return lit, nil
		}
		var layouts []string
		switch tp {
		case schema.TypeDate:
			layouts = []string{"2006-01-02"}
		case schema.TypeTimestamp:
			layouts = []string{time.RFC3339Nano, "2006-01-02 15:04:05", "2006-01-02T15:04:05"}
		}
		for _, layout := range layouts {
			if t, err := time.Parse(layout, v); err == nil && t.Nanosecond()%1000 == 0 {
				lit.StrVal = v
				return lit, nil
			}
		}
	case int, int8, int16, int32, int64, uint, uint8, uint16, uint32, uint64, float64, json.Number:
		if tp == schema.TypeInt {
			if f, ok := v.(float64); ok {
				if math.Abs(f) < 1<<53 && math.Trunc(f) == f {
					lit.IntVal = int64(f)
					return lit, nil
				}
			} else if n, err := strconv.ParseInt(fmt.Sprint(v), 10, 64); err == nil {
				lit.IntVal = n
				return lit, nil
			} else if n, err := strconv.ParseUint(fmt.Sprint(v), 10, 64); err == nil {
				lit.Exact = strconv.FormatUint(n, 10)
				return lit, nil
			}
		}
		if tp == schema.TypeFloat {
			if f, err := strconv.ParseFloat(fmt.Sprint(v), 64); err == nil && !math.IsNaN(f) && !math.IsInf(f, 0) {
				lit.Exact = fmt.Sprint(v)
				return lit, nil
			}
		}
	}
	return nil, fmt.Errorf("invalid %s literal %v", tp, value)
}
