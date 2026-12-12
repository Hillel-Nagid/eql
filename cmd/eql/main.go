package main

import (
	"bytes"
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"
	"time"

	"eql/pkg/checker"
	"eql/pkg/dialect"
	"eql/pkg/schema"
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
	case "check-batch":
		os.Exit(runCheckBatch(os.Args[2:]))
	case "check-fragment":
		os.Exit(runCheckFragment(os.Args[2:]))
	case "check-family", "check-pagination", "check-dml", "check-workload", "diff", "explain-diff", "replay":
		os.Exit(runWorkflow(sub, os.Args[2:], os.Stdin, os.Stdout))
	case "parse-ddl":
		os.Exit(runParseDDL(os.Args[2:]))
	case "dump-schema":
		os.Exit(runDumpSchema(os.Args[2:]))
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
	fmt.Fprintln(os.Stderr, `eql - Bounded SQL Equivalence Verifier (VeriEQL in Go 1.27 for MySQL & PostgreSQL 18)

Usage:
  eql check [flags]           Verify equivalence of Q1 and Q2 (static checks + bounded Z3 SMT)
  eql inspect [flags]         Static syntax, schema, and VeriEQL limitation check only (no Z3)
  eql check-batch [flags]     Verify N+1 per-item query against a batched SQL rewrite (+ key uniqueness)
  eql check-fragment [flags]  Verify an isolated CTE or subquery fragment with optional virtual context tables
  eql check-family --stdin    Verify coverage, disjointness and equivalence of conditional SQL variants
  eql check-pagination --stdin Compare offset and cursor endpoints page by page
  eql check-dml --stdin       Compare bounded target-table post-states (never executes writes)
  eql check-workload --stdin  Check weighted rewrite candidates with shared solver scopes
  eql diff --stdin            Compare live SELECT profiles or a fixture; snapshot evidence only
  eql replay --stdin          Replay a counterexample fixture on a disposable engine
  eql explain-diff --stdin    Compare plans by profile (analyze:true executes queries)
  eql parse-ddl [flags]       Parse MySQL or PostgreSQL 18 DDL into normalized JSON schema
  eql dump-schema [flags]     Introspect a live PostgreSQL or MySQL database into normalized JSON schema

Check / Inspect Flags:
  --dialect string        SQL dialect: postgres (PG18) or mysql (MySQL 8.0) (default "postgres")
  --ddl string            CREATE TABLE / ALTER TABLE DDL string or path to .sql file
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
  --application-contract  Compare caller-visible column and parameter signatures
  --cardinality string    Optional result constraint: one, zero_or_one, many
  --require-order         Require top-level ORDER BY in both statements
  --max-encoding-cost int Limit symbolic expansion before calling Z3
  --recursion-bound int   Opt into bounded recursive CTE unfolding
  --array-bound int       Symbolic array length bound independent of table size (default 3)
  --symbolic-now          Compare both statements at a shared arbitrary reference time
  --time-zone string      Session time zone (UTC only)
  --format string         Output format: json or compact (default "json")
  --stdin                 Read JSON request over flag defaults (JSON fields take precedence)
  --z3 string             Path to z3 binary (default "z3")

Check-Batch Flags (in addition to common flags):
  --q-item string          Per-item N+1 SQL query or file path
  --q-batch string         Batched replacement SQL query or file path
  --batch-key string       Output column in q-batch matching each parent key
  --parent-param string    Placeholder in q-item for the parent key (default "$1" PG / "?" MySQL)
  --parent-key-type string SQL type of parent key (auto-inferred from batch-key if omitted)
  --parent-unique          Assume parent keys are unique (default true)
  --batch-param string     Optional array/slice placeholder in q-batch (e.g. "$1", "sqlc.slice('ids')")
  --mode string            all_rows | ordered_rows | top_k | first_row | scalar_value | exists_bool
  --parent-query string    Actual parent query; use JSON parent_keys and parent_attributes for composite bindings
  --grouping string        group_by | key_by | first | last
  --top-k int              Take the first K of each ordered collection
  --chunk-size int         Concatenate results from batches of this many parents
  --missing-default string Default for missing batch keys: EMPTY_SET | NULL | 0 | FALSE | <SQL literal>

Check-Fragment Flags (in addition to common flags):
  --cte string             Extract and verify this named CTE from full WITH queries q1 and q2
  --context-ddl string     Optional CREATE TABLE DDL (inline or file) for abstract upstream CTEs

Dump-Schema Flags:
  --dialect string         SQL dialect: postgres or mysql (default "postgres")
  --dsn string             Live database DSN
  --db-schema string       Database/schema name to introspect (default "public" for PG, active DB for MySQL)
  --timeout duration       Introspection query timeout (default 15s)

JSON: use --stdin with parameter_contract, bindings (rewrite -> original), table_bounds,
application_contract and other options. Use <command> --help for workflow examples.
Live validation and fixture replay execute supplied SQL: use disposable databases.

Exit codes:
  0  EQUIVALENT or EQUIVALENT_BOUNDED (or static inspect / parse-ddl / dump-schema succeeded)
  1  NOT_EQUIVALENT, live difference, or performance regression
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
	contract := fs.Bool("application-contract", false, "Check caller-visible SQL signature")
	cardinality := fs.String("cardinality", "", "one, zero_or_one, or many")
	requireOrder := fs.Bool("require-order", false, "Require ordered results")
	cost := fs.Int64("max-encoding-cost", 0, "Maximum symbolic expansion cost")
	recursion := fs.Int("recursion-bound", 0, "Bounded recursive CTE depth")
	arrayBound := fs.Int("array-bound", 0, "Maximum symbolic array length (default 3)")
	symbolicNow := fs.Bool("symbolic-now", false, "Use a shared symbolic statement clock")
	timeZone := fs.String("time-zone", "", "Session time zone (UTC only)")
	format := fs.String("format", "json", "Output format: json or compact")
	fromStdin := fs.Bool("stdin", false, "Read JSON request from stdin")
	z3Bin := fs.String("z3", "z3", "Path to z3 binary")
	_ = fs.Parse(args)

	s, err := loadSchemaFile(*schemaPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error loading schema file: %v\n", err)
		return 2
	}
	req := checker.Request{
		Dialect:                dialect.Dialect(*dialectStr),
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
		MaxEncodingCost:        *cost,
		RecursionBound:         *recursion,
		ArrayBound:             *arrayBound,
		SymbolicNow:            *symbolicNow,
		TimeZone:               *timeZone,
	}
	if *contract || *requireOrder || *cardinality != "" {
		req.ApplicationContract = &checker.ApplicationContract{RequireOrder: *requireOrder, Cardinality: *cardinality}
	}
	if *fromStdin {
		if err := decodeRequest(os.Stdin, &req); err != nil {
			fmt.Fprintf(os.Stderr, "invalid JSON request on stdin: %v\n", err)
			return 2
		}
	}
	d, err := dialect.Parse(string(req.Dialect))
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		return 2
	}
	req.Dialect = d
	req.StaticOnly = staticOnly || req.StaticOnly

	res := checker.Check(context.Background(), req)

	return printResultAndExitCode(res, *format, staticOnly)
}

// Decode into an initialized request, so explicit JSON false and omitted
// options remain distinct. Do not silently ignore misspelled safety settings.
func decodeRequest(r io.Reader, dst any) error {
	data, err := io.ReadAll(r)
	if err != nil {
		return err
	}
	data = bytes.TrimSpace(data)
	if len(data) == 0 || data[0] != '{' {
		return fmt.Errorf("expected a JSON request object")
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.UseNumber()
	dec.DisallowUnknownFields()
	if err := dec.Decode(dst); err != nil {
		return err
	}
	if dec.Decode(new(any)) != io.EOF {
		return fmt.Errorf("expected a single JSON request")
	}
	return nil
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

func runCheckBatch(args []string) int {
	fs := flag.NewFlagSet("check-batch", flag.ExitOnError)
	dialectStr := fs.String("dialect", "postgres", "SQL dialect: postgres or mysql")
	ddlArg := fs.String("ddl", "", "CREATE TABLE DDL string or file path")
	schemaPath := fs.String("schema", "", "JSON schema file path")
	qItemArg := fs.String("q-item", "", "Per-item N+1 SQL query or file path")
	qBatchArg := fs.String("q-batch", "", "Batched SQL query or file path")
	batchKey := fs.String("batch-key", "", "Output column in q-batch matching parent key")
	parentParam := fs.String("parent-param", "", "Placeholder in q-item for parent key")
	parentKeyType := fs.String("parent-key-type", "", "SQL type of parent key")
	parentUnique := fs.Bool("parent-unique", true, "Assume parent keys are unique")
	batchParam := fs.String("batch-param", "", "Optional array/slice placeholder in q-batch")
	mode := fs.String("mode", string(checker.BatchModeAllRows), "Item mode: all_rows | ordered_rows | top_k | first_row | scalar_value | exists_bool")
	parentQuery := fs.String("parent-query", "", "SQL selecting the actual parents")
	grouping := fs.String("grouping", "", "group_by | key_by | first | last")
	topK := fs.Int("top-k", 0, "Per-parent top K")
	chunkSize := fs.Int("chunk-size", 0, "Parent chunk size")
	missingDef := fs.String("missing-default", "", "Missing key default: EMPTY_SET | NULL | 0 | FALSE | <SQL literal>")
	bound := fs.Int("bound", checker.DefaultMaxBound, "Max rows per base table")
	autoBound := fs.Bool("auto-bound", true, "Auto-bump bound for thresholds")
	strictNumeric := fs.Bool("strict-numeric", false, "Exact NUMERIC(p,s) scale and INT bounds")
	strictOrder := fs.Bool("strict-order", false, "Treat asymmetric ORDER BY as blocking")
	validateDSN := fs.String("validate-dsn", "", "Optional live DB DSN for CEGAR")
	minimize := fs.Bool("minimize", true, "Delta-minimize live counterexamples")
	timeout := fs.Duration("timeout", checker.DefaultTimeoutPerN, "Z3 timeout per bound")
	format := fs.String("format", "json", "Output format: json or compact")
	fromStdin := fs.Bool("stdin", false, "Read JSON checker.BatchRequest from stdin")
	z3Bin := fs.String("z3", "z3", "Path to z3 binary")
	_ = fs.Parse(args)

	s, err := loadSchemaFile(*schemaPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error loading schema: %v\n", err)
		return 2
	}
	req := checker.BatchRequest{
		Dialect:           dialect.Dialect(*dialectStr),
		DDL:               readFileOrInline(*ddlArg),
		Schema:            s,
		QPerItem:          readFileOrInline(*qItemArg),
		QBatch:            readFileOrInline(*qBatchArg),
		ParentParam:       *parentParam,
		ParentKeyType:     *parentKeyType,
		ParentQuery:       readFileOrInline(*parentQuery),
		Grouping:          *grouping,
		TopK:              *topK,
		ChunkSize:         *chunkSize,
		BatchKeyColumn:    *batchKey,
		BatchParam:        *batchParam,
		ItemMode:          checker.BatchItemMode(*mode),
		MissingKeyDefault: *missingDef,
		MaxBound:          *bound,
		AutoBound:         *autoBound,
		TimeoutPerN:       *timeout,
		StrictNumeric:     *strictNumeric,
		StrictOrderBy:     *strictOrder,
		Minimize:          *minimize,
		ValidateDSN:       *validateDSN,
		Z3Binary:          *z3Bin,
	}
	fs.Visit(func(f *flag.Flag) {
		if f.Name == "parent-unique" {
			req.ParentUnique = parentUnique
		}
	})
	if *fromStdin {
		if err := decodeRequest(os.Stdin, &req); err != nil {
			fmt.Fprintf(os.Stderr, "invalid JSON request on stdin: %v\n", err)
			return 2
		}
	}
	d, err := dialect.Parse(string(req.Dialect))
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		return 2
	}
	req.Dialect = d

	res := checker.CheckBatch(context.Background(), req)
	return printResultAndExitCode(res, *format, false)
}

func runCheckFragment(args []string) int {
	fs := flag.NewFlagSet("check-fragment", flag.ExitOnError)
	dialectStr := fs.String("dialect", "postgres", "SQL dialect: postgres or mysql")
	ddlArg := fs.String("ddl", "", "CREATE TABLE DDL string or file path")
	schemaPath := fs.String("schema", "", "JSON schema file path")
	contextDDL := fs.String("context-ddl", "", "Optional CREATE TABLE DDL for abstract upstream CTEs")
	q1Arg := fs.String("q1", "", "Query 1 SQL string or file path")
	q2Arg := fs.String("q2", "", "Query 2 SQL string or file path")
	targetCTE := fs.String("cte", "", "Optional target CTE name to extract and verify")
	bound := fs.Int("bound", checker.DefaultMaxBound, "Max rows per base table")
	autoBound := fs.Bool("auto-bound", true, "Auto-bump bound for thresholds")
	strictNumeric := fs.Bool("strict-numeric", false, "Exact NUMERIC(p,s) scale and INT bounds")
	strictOrder := fs.Bool("strict-order", false, "Treat asymmetric ORDER BY as blocking")
	validateDSN := fs.String("validate-dsn", "", "Optional live DB DSN for CEGAR")
	minimize := fs.Bool("minimize", true, "Delta-minimize live counterexamples")
	timeout := fs.Duration("timeout", checker.DefaultTimeoutPerN, "Z3 timeout per bound")
	format := fs.String("format", "json", "Output format: json or compact")
	fromStdin := fs.Bool("stdin", false, "Read JSON checker.FragmentRequest from stdin")
	z3Bin := fs.String("z3", "z3", "Path to z3 binary")
	_ = fs.Parse(args)

	s, err := loadSchemaFile(*schemaPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error loading schema: %v\n", err)
		return 2
	}
	req := checker.FragmentRequest{
		Dialect:       dialect.Dialect(*dialectStr),
		DDL:           readFileOrInline(*ddlArg),
		Schema:        s,
		ContextDDL:    readFileOrInline(*contextDDL),
		Q1:            readFileOrInline(*q1Arg),
		Q2:            readFileOrInline(*q2Arg),
		TargetCTE:     *targetCTE,
		MaxBound:      *bound,
		AutoBound:     *autoBound,
		TimeoutPerN:   *timeout,
		StrictNumeric: *strictNumeric,
		StrictOrderBy: *strictOrder,
		Minimize:      *minimize,
		ValidateDSN:   *validateDSN,
		Z3Binary:      *z3Bin,
	}
	if *fromStdin {
		if err := decodeRequest(os.Stdin, &req); err != nil {
			fmt.Fprintf(os.Stderr, "invalid JSON request on stdin: %v\n", err)
			return 2
		}
	}
	d, err := dialect.Parse(string(req.Dialect))
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		return 2
	}
	req.Dialect = d

	res := checker.CheckFragment(context.Background(), req)
	return printResultAndExitCode(res, *format, false)
}

func runDumpSchema(args []string) int {
	fs := flag.NewFlagSet("dump-schema", flag.ExitOnError)
	dialectStr := fs.String("dialect", "postgres", "SQL dialect: postgres or mysql")
	dsn := fs.String("dsn", "", "Live PostgreSQL or MySQL DSN")
	dbSchema := fs.String("db-schema", "", "Database/schema name (defaults to public on Postgres or active DB on MySQL)")
	timeout := fs.Duration("timeout", 15*time.Second, "Introspection timeout")
	_ = fs.Parse(args)

	d, err := dialect.Parse(*dialectStr)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}
	if strings.TrimSpace(*dsn) == "" {
		fmt.Fprintln(os.Stderr, "error: --dsn is required for dump-schema")
		return 2
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()

	s, warnings, err := schema.IntrospectDB(ctx, d, *dsn, *dbSchema)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error introspecting %s schema: %v\n", d, err)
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

func loadSchemaFile(path string) (*schema.Schema, error) {
	if path == "" {
		return nil, nil
	}
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	// Accept either a raw schema.Schema JSON object or a wrapped {dialect, schema} payload
	// emitted by `eql parse-ddl` / `eql dump-schema`.
	var wrapped struct {
		Schema *schema.Schema `json:"schema"`
	}
	if err := json.Unmarshal(data, &wrapped); err == nil && wrapped.Schema != nil && len(wrapped.Schema.Tables) > 0 {
		return wrapped.Schema, nil
	}
	s := &schema.Schema{}
	if err := json.Unmarshal(data, s); err != nil {
		return nil, err
	}
	return s, nil
}

func printResultAndExitCode(res checker.Result, format string, staticOnly bool) int {
	switch strings.ToLower(format) {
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
