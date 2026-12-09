package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"
	"time"

	"sqleql/pkg/checker"
	"sqleql/pkg/dialect"
	"sqleql/pkg/schema"
)

func main() {
	if len(os.Args) < 2 {
		printUsage()
		os.Exit(2)
	}

	sub := os.Args[1]
	switch sub {
	case "check":
		os.Exit(runCheck(os.Args[2:], false))
	case "inspect":
		os.Exit(runCheck(os.Args[2:], true))
	case "parse-ddl":
		os.Exit(runParseDDL(os.Args[2:]))
	case "-h", "--help", "help":
		printUsage()
		os.Exit(0)
	default:
		fmt.Fprintf(os.Stderr, "unknown subcommand %q\n\n", sub)
		printUsage()
		os.Exit(2)
	}
}

func printUsage() {
	fmt.Fprintln(os.Stderr, `sqleql - Bounded SQL Equivalence Verifier (VeriEQL in Go 1.27 for MySQL & PostgreSQL 18)

Usage:
  sqleql check [flags]       Verify equivalence of Q1 and Q2 (static checks + bounded Z3 SMT)
  sqleql inspect [flags]     Static syntax, schema, and VeriEQL limitation check only (no Z3)
  sqleql parse-ddl [flags]   Parse MySQL or PostgreSQL 18 DDL into normalized JSON schema

Check / Inspect Flags:
  --dialect string        SQL dialect: postgres (PG18) or mysql (MySQL 8.0) (default "postgres")
  --ddl string            CREATE TABLE DDL string or path to .sql file
  --schema string         Path to JSON schema file (alternative to --ddl)
  --q1 string             Original SQL query or path to .sql file
  --q2 string             Candidate/rewritten SQL query or path to .sql file
  --bound int             Max rows per base table (checks 0..N incrementally) (default 3)
  --auto-bound            Automatically raise bound for LIMIT/OFFSET, HAVING, and window thresholds (default true)
  --auto-bound-cap int    Maximum cardinality bound when --auto-bound is active (default 6)
  --strict-numeric        Model exact NUMERIC(p,s) scale and INT2/INT4/INT8 column value bounds
  --check-overflow        Detect asymmetric INT2/INT4/INT8 arithmetic overflow between Q1 and Q2
  --validate-dsn string   Optional live PG18/MySQL DSN to confirm counterexamples & filter spurious models (CEGAR)
  --minimize              Delta-minimize live-confirmed counterexamples to 1-minimal row sets (default true)
  --cegar-rounds int      Max spurious CEGAR refinement rounds per bound when --validate-dsn is set (default 3)
  --timeout duration      Z3 timeout per cardinality bound (default 5s)
  --strict-order          Treat asymmetric top-level ORDER BY as blocking mismatch
  --format string         Output format: json or compact (default "json")
  --stdin                 Read JSON checker.Request from stdin
  --z3 string             Path to z3 binary (default "z3")

Exit codes:
  0  EQUIVALENT or EQUIVALENT_BOUNDED (or static inspect passed)
  1  NOT_EQUIVALENT (counterexample found)
  2  INVALID_QUERY, UNSUPPORTED, UNKNOWN, or CLI usage error`)
}

func runCheck(args []string, staticOnly bool) int {
	fs := flag.NewFlagSet("check", flag.ExitOnError)
	dialectStr := fs.String("dialect", "postgres", "SQL dialect: postgres or mysql")
	ddlArg := fs.String("ddl", "", "CREATE TABLE DDL string or file path")
	schemaPath := fs.String("schema", "", "JSON schema file path")
	q1Arg := fs.String("q1", "", "Query 1 SQL string or file path")
	q2Arg := fs.String("q2", "", "Query 2 SQL string or file path")
	bound := fs.Int("bound", checker.DefaultMaxBound, "Max rows per base table (0..N)")
	autoBound := fs.Bool("auto-bound", true, "Automatically raise bound for LIMIT/HAVING/window thresholds")
	autoBoundCap := fs.Int("auto-bound-cap", checker.DefaultAutoBoundCap, "Max bound when --auto-bound is active")
	strictNumeric := fs.Bool("strict-numeric", false, "Exact NUMERIC(p,s) scale and INT bit-width bounds")
	checkOverflow := fs.Bool("check-overflow", false, "Detect asymmetric INT2/INT4/INT8 arithmetic overflow")
	validateDSN := fs.String("validate-dsn", "", "Optional live PG18/MySQL DSN for CEGAR counterexample validation")
	minimize := fs.Bool("minimize", true, "Delta-minimize live-confirmed counterexamples")
	cegarRounds := fs.Int("cegar-rounds", checker.DefaultMaxCEGARRounds, "Max CEGAR rounds per bound")
	timeout := fs.Duration("timeout", checker.DefaultTimeoutPerN, "Z3 timeout per bound")
	strictOrder := fs.Bool("strict-order", false, "Treat asymmetric ORDER BY as blocking")
	format := fs.String("format", "json", "Output format: json or compact")
	fromStdin := fs.Bool("stdin", false, "Read JSON request from stdin")
	z3Bin := fs.String("z3", "z3", "Path to z3 binary")
	_ = fs.Parse(args)

	var req checker.Request
	if *fromStdin {
		raw, err := io.ReadAll(os.Stdin)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error reading stdin: %v\n", err)
			return 2
		}
		if err := json.Unmarshal(raw, &req); err != nil {
			fmt.Fprintf(os.Stderr, "invalid JSON request on stdin: %v\n", err)
			return 2
		}
		if staticOnly {
			req.StaticOnly = true
		}
		if req.Z3Binary == "" {
			req.Z3Binary = *z3Bin
		}
	} else {
		d, err := dialect.Parse(*dialectStr)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", err)
			return 2
		}
		var s *schema.Schema
		if *schemaPath != "" {
			data, err := os.ReadFile(*schemaPath)
			if err != nil {
				fmt.Fprintf(os.Stderr, "error reading schema file: %v\n", err)
				return 2
			}
			s = &schema.Schema{}
			if err := json.Unmarshal(data, s); err != nil {
				fmt.Fprintf(os.Stderr, "error parsing schema JSON: %v\n", err)
				return 2
			}
		}
		req = checker.Request{
			Dialect:                d,
			DDL:                    readFileOrInline(*ddlArg),
			Schema:                 s,
			Q1:                     readFileOrInline(*q1Arg),
			Q2:                     readFileOrInline(*q2Arg),
			MaxBound:               *bound,
			AutoBound:              *autoBound,
			AutoBoundCap:           *autoBoundCap,
			StrictNumeric:          *strictNumeric,
			CheckOverflow:          *checkOverflow,
			ValidateDSN:            *validateDSN,
			MinimizeCounterexample: *minimize,
			MaxCEGARRounds:         *cegarRounds,
			TimeoutPerN:            *timeout,
			StrictOrderBy:          *strictOrder,
			StaticOnly:             staticOnly,
			Z3Binary:               *z3Bin,
		}
	}

	res := checker.Check(context.Background(), req)

	switch strings.ToLower(*format) {
	case "compact", "text":
		fmt.Print(res.FormatCompact())
	default:
		fmt.Println(res.FormatJSON(true))
	}

	switch res.Verdict {
	case checker.VerdictEquivalent, checker.VerdictEquivalentBounded:
		return 0
	case checker.VerdictNotEquivalent:
		return 1
	default:
		if staticOnly && len(res.BlockingIssues) == 0 {
			return 0
		}
		return 2
	}
}

func runParseDDL(args []string) int {
	fs := flag.NewFlagSet("parse-ddl", flag.ExitOnError)
	dialectStr := fs.String("dialect", "postgres", "SQL dialect: postgres or mysql")
	ddlArg := fs.String("ddl", "", "DDL string or file path (reads stdin if empty)")
	_ = fs.Parse(args)

	d, err := dialect.Parse(*dialectStr)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	var ddl string
	if *ddlArg != "" {
		ddl = readFileOrInline(*ddlArg)
	} else {
		raw, err := io.ReadAll(os.Stdin)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error reading stdin: %v\n", err)
			return 2
		}
		ddl = string(raw)
	}

	s, warnings, err := schema.ParseDDL(d, ddl)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error parsing %s DDL: %v\n", d, err)
		return 2
	}
	payload := struct {
		Dialect  dialect.Dialect `json:"dialect"`
		Schema   *schema.Schema  `json:"schema"`
		Warnings []string        `json:"warnings,omitempty"`
	}{
		Dialect:  d,
		Schema:   s,
		Warnings: warnings,
	}
	b, _ := json.MarshalIndent(payload, "", "  ")
	fmt.Println(string(b))
	return 0
}

func readFileOrInline(arg string) string {
	if arg == "" {
		return ""
	}
	info, err := os.Stat(arg)
	if err == nil && !info.IsDir() {
		if data, err := os.ReadFile(arg); err == nil {
			return string(data)
		}
	}
	return arg
}

// Keep time import referenced for flag.Duration compatibility.
var _ = time.Second
