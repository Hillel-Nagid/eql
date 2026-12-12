package smt

import (
	"bufio"
	"context"
	"fmt"
	"io"
	"os/exec"
	"strings"
	"time"
)

// An incremental engine belongs to one sequential workload. Keep a small
// number of solver processes (one per common cardinality) so adjacent candidates
// can share exactly matching prefixes of declarations and assertions. No
// candidate-specific assertions, exclusions or model values may cross checks.
func NewIncrementalEngine(binary string) *Engine {
	e := NewEngine(binary)
	e.sessions = make(map[int]*session)
	return e
}

func (e *Engine) Close() {
	for k, s := range e.sessions {
		s.close()
		delete(e.sessions, k)
	}
}

type session struct {
	cmd    *exec.Cmd
	in     io.WriteCloser
	out    *bufio.Reader
	blocks []string
}

func openSession(binary string) (*session, error) {
	cmd := exec.CommandContext(context.Background(), binary, "-smt2", "-in")
	configureCmdProcessGroup(cmd)
	in, err := cmd.StdinPipe()
	if err != nil {
		return nil, err
	}
	out, err := cmd.StdoutPipe()
	if err != nil {
		in.Close()
		return nil, err
	}
	if err := cmd.Start(); err != nil {
		in.Close()
		return nil, err
	}
	return &session{cmd: cmd, in: in, out: bufio.NewReader(out)}, nil
}

func (s *session) close() {
	s.in.Close()
	_ = s.cmd.Cancel()
	_ = s.cmd.Wait()
}

// Build blocks from complete commands, never by splitting user literals on
// newlines. Only a byte-for-byte equal prefix can stay in the solver.
func (s *session) prepare(script *Script) string {
	var b strings.Builder
	if s.blocks == nil {
		b.WriteString("(set-option :produce-models true)\n(set-logic ALL)\n")
	}
	blocks := make([]string, 0)
	for _, cmds := range [][]string{script.decls, script.asserts} {
		for len(cmds) > 0 {
			n := min(64, len(cmds))
			blocks = append(blocks, strings.Join(cmds[:n], "\n"))
			cmds = cmds[n:]
		}
	}
	same := 0
	for same < min(len(blocks), len(s.blocks)) && blocks[same] == s.blocks[same] {
		same++
	}
	if n := len(s.blocks) - same; n > 0 {
		fmt.Fprintf(&b, "(pop %d)\n", n)
	}
	for _, block := range blocks[same:] {
		b.WriteString("(push 1)\n")
		b.WriteString(block)
		b.WriteByte('\n')
	}
	s.blocks = blocks
	b.WriteString("(check-sat)\n")
	return b.String()
}

func (s *session) exchange(query string) (string, error) {
	if _, err := io.WriteString(s.in, query+"(echo \"EQL_DONE\")\n"); err != nil {
		return "", err
	}
	var response strings.Builder
	for {
		line, err := s.out.ReadString('\n')
		if err != nil {
			return "", err
		}
		if strings.TrimSpace(line) == "EQL_DONE" {
			return strings.TrimSpace(response.String()), nil
		}
		response.WriteString(line)
	}
}

func (e *Engine) solve(ctx context.Context, script *Script, vars []string, bound int, timeout time.Duration) (res SolveResult) {
	if e.sessions == nil || bound > 6 {
		return e.Solver.Solve(ctx, script.Render(vars), timeout)
	}
	start := time.Now()
	defer func() { res.Elapsed = time.Since(start) }()
	if timeout > 0 {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, timeout)
		defer cancel()
	}
	s := e.sessions[bound]
	if s == nil {
		var err error
		s, err = openSession(e.Solver.Binary)
		if err != nil {
			return SolveResult{Status: StatusError, ErrMsg: err.Error()}
		}
		e.sessions[bound] = s
	}
	stop := context.AfterFunc(ctx, func() { _ = s.cmd.Cancel() })
	defer func() {
		if !stop() || res.Status == StatusError || ctx.Err() != nil {
			s.close()
			delete(e.sessions, bound)
			if ctx.Err() != nil {
				res = SolveResult{Status: StatusTimeout, ErrMsg: ctx.Err().Error()}
			}
		}
	}()
	status, err := s.exchange(s.prepare(script))
	if err != nil {
		return SolveResult{Status: StatusError, ErrMsg: err.Error()}
	}
	switch Status(status) {
	case StatusUnsat, StatusUnknown:
		return SolveResult{Status: Status(status)}
	case StatusSat:
		res.Status = StatusSat
		if len(vars) == 0 {
			return res
		}
		text, err := s.exchange("(get-value (" + strings.Join(vars, " ") + "))\n")
		if err == nil {
			res.Values, err = parseGetValue(text)
		}
		if err != nil || strings.HasPrefix(text, "(error") {
			return SolveResult{Status: StatusError, ErrMsg: fmt.Sprintf("cannot decode incremental model: %v", err)}
		}
		return res
	default:
		return SolveResult{Status: StatusError, ErrMsg: "unexpected incremental response: " + status}
	}
}
