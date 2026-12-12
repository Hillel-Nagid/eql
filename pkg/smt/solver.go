package smt

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"math/big"
	"os/exec"
	"strings"
	"time"
)

// Status represents the Z3 check-sat result.
type Status string

const (
	StatusSat     Status = "sat"
	StatusUnsat   Status = "unsat"
	StatusUnknown Status = "unknown"
	StatusTimeout Status = "timeout"
	StatusError   Status = "error"
)

// SolveResult holds the Z3 outcome and decoded model values (when Status == StatusSat).
type SolveResult struct {
	Status  Status
	Values  map[string]ModelVal
	Elapsed time.Duration
	ErrMsg  string
}

// ModelVal holds a scalar value returned by Z3 (get-value ...).
type ModelVal struct {
	Raw      string
	Kind     Sort
	BoolVal  bool
	IntVal   int64
	FloatVal float64
	exact    *big.Rat
}

// Solver invokes an external Z3 binary via SMT-LIB2 over stdin/stdout.
type Solver struct {
	Binary string // defaults to "z3"
}

func NewSolver(binary string) *Solver {
	if binary == "" {
		binary = "z3"
	}
	return &Solver{Binary: binary}
}

// Solve executes the SMT-LIB2 script in Z3 with the given context/timeout.
func (s *Solver) Solve(ctx context.Context, script string, timeout time.Duration) SolveResult {
	start := time.Now()
	if timeout > 0 {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, timeout)
		defer cancel()
	}

	args := []string{"-smt2", "-in"}
	if timeout > 0 {
		ms := timeout.Milliseconds()
		if ms < 100 {
			ms = 100
		}
		args = append(args, fmt.Sprintf("-T:%d", int((ms+999)/1000)+1))
	}

	cmd := exec.CommandContext(ctx, s.Binary, args...)
	configureCmdProcessGroup(cmd)

	cmd.Stdin = strings.NewReader(script)
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr

	err := cmd.Run()
	elapsed := time.Since(start)

	outStr := strings.TrimSpace(stdout.String())
	if errors.Is(ctx.Err(), context.DeadlineExceeded) {
		return SolveResult{Status: StatusTimeout, Elapsed: elapsed, ErrMsg: "Z3 solver timed out"}
	}

	lines := strings.Split(outStr, "\n")
	if len(lines) == 0 || strings.TrimSpace(lines[0]) == "" {
		msg := strings.TrimSpace(stderr.String())
		if msg == "" && err != nil {
			msg = err.Error()
		}
		return SolveResult{Status: StatusError, Elapsed: elapsed, ErrMsg: fmt.Sprintf("Z3 produced no status: %s", msg)}
	}

	first := strings.TrimSpace(lines[0])
	switch first {
	case "unsat":
		return SolveResult{Status: StatusUnsat, Elapsed: elapsed}
	case "unknown":
		return SolveResult{Status: StatusUnknown, Elapsed: elapsed, ErrMsg: "Z3 returned unknown"}
	case "timeout":
		return SolveResult{Status: StatusTimeout, Elapsed: elapsed, ErrMsg: "Z3 timed out"}
	case "sat":
		rest := strings.TrimSpace(strings.Join(lines[1:], "\n"))
		vals, parseErr := parseGetValue(rest)
		if parseErr != nil {
			return SolveResult{Status: StatusError, Elapsed: elapsed, ErrMsg: fmt.Sprintf("failed to parse Z3 model: %v", parseErr)}
		}
		return SolveResult{Status: StatusSat, Values: vals, Elapsed: elapsed}
	default:
		// Sometimes Z3 outputs an error line before/instead of status.
		return SolveResult{Status: StatusError, Elapsed: elapsed, ErrMsg: fmt.Sprintf("unexpected Z3 output: %s %s", outStr, strings.TrimSpace(stderr.String()))}
	}
}

// S-expression parser for Z3's `(get-value (...))` output.
type sexpr struct {
	atom string
	list []sexpr
}

func parseGetValue(input string) (map[string]ModelVal, error) {
	out := make(map[string]ModelVal)
	input = strings.TrimSpace(input)
	if input == "" {
		return out, nil
	}
	tokens := tokenizeSExpr(input)
	idx := 0
	node, err := parseSExprNode(tokens, &idx)
	if err != nil {
		return nil, err
	}
	for _, pair := range node.list {
		if len(pair.list) != 2 {
			continue
		}
		name := pair.list[0].atom
		mv, err := decodeSExprVal(pair.list[1])
		if err != nil {
			return nil, fmt.Errorf("var %s: %w", name, err)
		}
		out[name] = mv
	}
	return out, nil
}

func tokenizeSExpr(s string) []string {
	var tokens []string
	i := 0
	n := len(s)
	for i < n {
		c := s[i]
		if c == ' ' || c == '\t' || c == '\n' || c == '\r' {
			i++
			continue
		}
		if c == '(' || c == ')' {
			tokens = append(tokens, string(c))
			i++
			continue
		}
		start := i
		for i < n && s[i] != ' ' && s[i] != '\t' && s[i] != '\n' && s[i] != '\r' && s[i] != '(' && s[i] != ')' {
			i++
		}
		tokens = append(tokens, s[start:i])
	}
	return tokens
}

func parseSExprNode(tokens []string, idx *int) (sexpr, error) {
	if *idx >= len(tokens) {
		return sexpr{}, fmt.Errorf("unexpected EOF in S-expression")
	}
	tok := tokens[*idx]
	*idx++
	if tok != "(" {
		return sexpr{atom: tok}, nil
	}
	var list []sexpr
	for *idx < len(tokens) && tokens[*idx] != ")" {
		child, err := parseSExprNode(tokens, idx)
		if err != nil {
			return sexpr{}, err
		}
		list = append(list, child)
	}
	if *idx >= len(tokens) {
		return sexpr{}, fmt.Errorf("unclosed '(' in S-expression")
	}
	*idx++ // consume ')'
	return sexpr{list: list}, nil
}

func modelNumber(raw string, kind Sort, exact *big.Rat) ModelVal {
	mv := ModelVal{Raw: raw, Kind: kind, exact: exact}
	if exact.IsInt() && exact.Num().IsInt64() {
		mv.IntVal = exact.Num().Int64()
	}
	mv.FloatVal, _ = exact.Float64()
	return mv
}

func decodeSExprVal(node sexpr) (ModelVal, error) {
	if len(node.list) == 0 {
		a := node.atom
		if a == "true" {
			return ModelVal{Raw: a, Kind: SortBool, BoolVal: true}, nil
		}
		if a == "false" {
			return ModelVal{Raw: a, Kind: SortBool, BoolVal: false}, nil
		}
		if v, ok := new(big.Rat).SetString(a); ok {
			kind := SortInt
			if strings.ContainsAny(a, ".eE") || !v.IsInt() {
				kind = SortReal
			}
			return modelNumber(a, kind, v), nil
		}
		return ModelVal{}, fmt.Errorf("unsupported model atom %q", a)
	}

	op := node.list[0].atom
	switch op {
	case "-":
		if len(node.list) == 2 {
			sub, err := decodeSExprVal(node.list[1])
			if err != nil {
				return ModelVal{}, err
			}
			if sub.exact != nil {
				return modelNumber("(- "+sub.Raw+")", sub.Kind, new(big.Rat).Neg(sub.exact)), nil
			}
		}
	case "/":
		if len(node.list) == 3 {
			num, err := decodeSExprVal(node.list[1])
			if err != nil {
				return ModelVal{}, err
			}
			den, err := decodeSExprVal(node.list[2])
			if err != nil {
				return ModelVal{}, err
			}
			if num.exact != nil && den.exact != nil && den.exact.Sign() != 0 {
				val := new(big.Rat).Quo(num.exact, den.exact)
				return modelNumber(fmt.Sprintf("(/ %s %s)", num.Raw, den.Raw), SortReal, val), nil
			}
		}
	}
	return ModelVal{}, fmt.Errorf("unsupported model expression %q", op)
}
