package frontend

import (
	"fmt"
	"math"

	"eql/pkg/dialect"
	"eql/pkg/ir"
	"eql/pkg/schema"
)

// AnalyzeOptions configures static analysis and VeriEQL limitation checks.
type AnalyzeOptions struct {
	MaxBound       int             // Planned VeriEQL upper bound (used for Small-Scope Hypothesis checks)
	StrictOrderBy  bool            // If true, asymmetric top-level ORDER BY is treated as a blocking semantic mismatch
	BindParameters ParameterBinder // optional caller-supplied parameter contract and binding map
	SymbolicNow    bool            // Compare both queries at the same arbitrary statement instant.
	TimeZone       string          // Session time zone; empty defaults to UTC.
}

// AnalyzeSingle parses, schema-checks, and lowers a single SQL query into IR.
func AnalyzeSingle(d dialect.Dialect, queryID, sql string, s *schema.Schema) *SingleAnalysis {
	return AnalyzeSingleWithOptions(d, queryID, sql, s, AnalyzeOptions{})
}

// AnalyzeSingleWithOptions applies the same clock settings as pair analysis.
func AnalyzeSingleWithOptions(d dialect.Dialect, queryID, sql string, s *schema.Schema, opts AnalyzeOptions) *SingleAnalysis {
	if opts.TimeZone != "" && !isUTCZone(opts.TimeZone) {
		return &SingleAnalysis{QueryID: queryID, Issues: []Issue{{
			Code: CodeUnsupportedExpr, Severity: SeverityBlocking, Category: CategoryUnsupported,
			Query: queryID, Feature: "TIME ZONE", Message: "only UTC session time is supported",
		}}}
	}
	switch d {
	case dialect.MySQL:
		return analyzeMySQL(queryID, sql, s, opts)
	case dialect.Postgres:
		return analyzePostgres(queryID, sql, s, opts)
	default:
		return &SingleAnalysis{
			QueryID: queryID,
			Issues: []Issue{{
				Code:     CodeSyntaxError,
				Severity: SeverityBlocking,
				Category: CategorySyntax,
				Query:    queryID,
				Message:  fmt.Sprintf("unsupported dialect %q", d),
			}},
		}
	}
}

// AnalyzePair runs full static syntax, schema, and VeriEQL capability/limitation analysis
// across both queries (Q1, Q2) before any SMT solving begins.
func AnalyzePair(d dialect.Dialect, q1, q2 string, s *schema.Schema, opts AnalyzeOptions) *PairAnalysis {
	if opts.MaxBound <= 0 {
		opts.MaxBound = 3
	}

	pa := &PairAnalysis{
		RecommendedMinBound: 1,
	}

	if s == nil || len(s.Tables) == 0 {
		pa.Issues = append(pa.Issues, Issue{
			Code:     CodeMissingSchema,
			Severity: SeverityBlocking,
			Category: CategorySchema,
			Query:    "pair",
			Feature:  "SCHEMA",
			Message:  "schema with at least one table is required for static validation and bounded SMT verification",
			Hint:     "supply table definitions via CREATE TABLE DDL (--ddl) or JSON schema (--schema)",
		})
		return pa
	}

	pa.Q1 = AnalyzeSingleWithOptions(d, "q1", q1, s, opts)
	pa.Q2 = AnalyzeSingleWithOptions(d, "q2", q2, s, opts)
	pa.Issues = append(pa.Issues, pa.Q1.Issues...)
	pa.Issues = append(pa.Issues, pa.Q2.Issues...)

	if pa.Q1.HasBlocking() || pa.Q2.HasBlocking() || pa.Q1.IR == nil || pa.Q2.IR == nil {
		return pa
	}

	// 0. Unify symbolic parameter types across Q1 and Q2 before structural/SMT checks.
	bind := func(source, rewrite map[string]*ParameterInput) error {
		// Capture independent driver types before verification aligns names
		// and substitutes the original parameter domain into the candidate.
		pa.Q1.captureTypes(source)
		pa.Q2.captureTypes(rewrite)
		if opts.BindParameters != nil {
			return opts.BindParameters(source, rewrite)
		}
		return nil
	}
	if err := unifyParamTypes(pa.Q1.IR, pa.Q2.IR, bind); err != nil {
		pa.Issues = append(pa.Issues, Issue{
			Code: "INVALID_PARAMETER_CONTRACT", Severity: SeverityBlocking, Category: CategorySemantics,
			Query: "pair", Feature: "PARAMETERS", Message: err.Error(),
		})
		return pa
	}

	// 1. Output column count check (avoids VeriEQL's -1 mismatch hazard & short-circuits Z3).
	c1, c2 := pa.Q1.Profile.OutputColumns, pa.Q2.Profile.OutputColumns
	if c1 != c2 {
		pa.Issues = append(pa.Issues, Issue{
			Code:     CodeColumnCountMismatch,
			Severity: SeverityBlocking,
			Category: CategorySemantics,
			Query:    "pair",
			Feature:  "PROJECTION",
			Message:  fmt.Sprintf("output column count mismatch: q1 returns %d columns, q2 returns %d columns", c1, c2),
			Hint:     "ensure the rewritten query projects the exact same number and order of columns as the original query",
		})
		return pa
	}

	for i, a := range pa.Q1.IR.OutputAttrs() {
		b := pa.Q2.IR.OutputAttrs()[i]
		// Interned strings, calendar days and integers all use SMT Int, but
		// accidental equality of those representations is not SQL equality.
		if !comparableTypes(a.Type, b.Type, d == dialect.MySQL) ||
			(ir.IsCollection(a.Type) || ir.IsCollection(b.Type)) && a.Type != b.Type {
			pa.Issues = append(pa.Issues, Issue{
				Code: CodeUnsupportedExpr, Severity: SeverityBlocking, Category: CategoryUnsupported,
				Query: "pair", Feature: "PROJECTION",
				Message: fmt.Sprintf("cannot compare output %d of type %s with %s", i+1, a.Type, b.Type),
			})
			return pa
		}
	}

	// 2. Bag vs List semantics & asymmetric ORDER BY detection.
	ord1, ord2 := pa.Q1.Profile.HasOrderBy, pa.Q2.Profile.HasOrderBy
	lim1, lim2 := pa.Q1.Profile.HasLimit, pa.Q2.Profile.HasLimit
	if ord1 && ord2 {
		pa.UseListSemantics = true
		pa.Issues = append(pa.Issues, Issue{
			Code:     CodeOrderByTiesCaveat,
			Severity: SeverityCaveat,
			Category: CategoryLimitation,
			Query:    "pair",
			Feature:  "ORDER BY",
			Message:  "list semantics active; if ORDER BY keys do not uniquely determine row order, SQL ties are non-deterministic in production DBs",
			Hint:     "add a unique tie-breaker column (e.g. primary key) to ORDER BY if deterministic ordering is required",
		})
	} else if ord1 != ord2 {
		sev := SeverityCaveat
		if opts.StrictOrderBy {
			sev = SeverityBlocking
		}
		pa.Issues = append(pa.Issues, Issue{
			Code:     CodeAsymmetricOrderBy,
			Severity: sev,
			Category: CategorySemantics,
			Query:    "pair",
			Feature:  "ORDER BY",
			Message:  fmt.Sprintf("asymmetric top-level ORDER BY (q1 has ORDER BY=%v, q2 has ORDER BY=%v); bag semantics will ignore row ordering", ord1, ord2),
			Hint:     "preserve top-level ORDER BY if callers rely on sorted output",
		})
	}

	// 3. LIMIT without ORDER BY (non-deterministic row subset).
	if (lim1 && !ord1) || (lim2 && !ord2) {
		pa.Issues = append(pa.Issues, Issue{
			Code:     CodeLimitWithoutOrderBy,
			Severity: SeverityCaveat,
			Category: CategoryLimitation,
			Query:    "pair",
			Feature:  "LIMIT",
			Message:  "LIMIT/OFFSET without ORDER BY returns an implementation-dependent arbitrary subset in MySQL and PostgreSQL",
			Hint:     "add an ORDER BY with deterministic tie-breakers before LIMIT when verifying strict equivalence",
		})
	}

	// 4. Small-Scope Hypothesis check (VeriEQL OOPSLA'24 §6.2):
	// LIMIT/OFFSET, HAVING COUNT(...) > K, and window frame offsets require bound > K.
	maxThresh := max(
		pa.Q1.Profile.MaxLimitOffset,
		pa.Q2.Profile.MaxLimitOffset,
		pa.Q1.Profile.MaxCountThreshold,
		pa.Q2.Profile.MaxCountThreshold,
		pa.Q1.Profile.MaxWindowThreshold,
		pa.Q2.Profile.MaxWindowThreshold,
	)
	if maxThresh > 0 {
		rec := int(min(maxThresh, int64(math.MaxInt-1))) + 1
		if rec > pa.RecommendedMinBound {
			pa.RecommendedMinBound = rec
		}
		if int64(opts.MaxBound) <= maxThresh {
			pa.Issues = append(pa.Issues, Issue{
				Code:     CodeSmallScopeThreshold,
				Severity: SeverityCaveat,
				Category: CategoryLimitation,
				Query:    "pair",
				Feature:  "BOUNDED_VERIFICATION",
				Message:  fmt.Sprintf("query contains cardinality threshold %d (LIMIT/OFFSET, HAVING COUNT, or window frame), which exceeds max_bound=%d; VeriEQL bounded check may miss counterexamples requiring >= %d rows (Small-Scope Hypothesis limit)", maxThresh, opts.MaxBound, rec),
				Hint:     fmt.Sprintf("increase --bound to at least %d (or enable --auto-bound) or validate cardinality-sensitive clauses with DB testing", rec),
			})
		}
	}

	if pa.Q1.Profile.HasRowNumber || pa.Q2.Profile.HasRowNumber {
		pa.Issues = append(pa.Issues, Issue{
			Code:     CodeWindowTiesCaveat,
			Severity: SeverityCaveat,
			Category: CategoryLimitation,
			Query:    "pair",
			Feature:  "ROW_NUMBER",
			Message:  "ROW_NUMBER() over non-unique ORDER BY keys breaks ties arbitrarily in production DBs",
			Hint:     "include a unique tie-breaker (e.g. primary key) in ROW_NUMBER() OVER (ORDER BY ...) for deterministic results",
		})
	}

	// 5. Integrity constraint coverage caveat (VeriEQL OOPSLA'24 §6.3: >75% of refutations without ICs are spurious).
	if !s.HasIntegrityConstraints() {
		pa.Issues = append(pa.Issues, Issue{
			Code:     CodeMissingConstraints,
			Severity: SeverityCaveat,
			Category: CategoryLimitation,
			Query:    "pair",
			Feature:  "INTEGRITY_CONSTRAINTS",
			Message:  "schema defines no PRIMARY KEY, NOT NULL, UNIQUE, FOREIGN KEY, or CHECK constraints; counterexamples may use NULLs or duplicates impossible in production",
			Hint:     "pass full production CREATE TABLE DDL with NOT NULL, PK, FK, and CHECK constraints to prevent spurious counterexamples",
		})
	}

	// 6. Data-type & dialect approximation caveats.
	if pa.Q1.Profile.HasTimestampColumn || pa.Q2.Profile.HasTimestampColumn {
		pa.Issues = append(pa.Issues, Issue{
			Code:     CodeTimestampPrecision,
			Severity: SeverityCaveat,
			Category: CategoryLimitation,
			Query:    "pair",
			Feature:  "TIMESTAMP",
			Message:  "TIMESTAMP/DATETIME values are modeled at microsecond UTC resolution; daylight-saving timezone transitions and calendar INTERVAL arithmetic are not evaluated",
			Hint:     "verify DST or calendar-interval timestamp arithmetic directly on the target DB",
		})
	}
	if d == dialect.MySQL && (pa.Q1.Profile.HasImplicitCollate || pa.Q2.Profile.HasImplicitCollate) {
		pa.Issues = append(pa.Issues, Issue{
			Code:     CodeCollationCaveat,
			Severity: SeverityCaveat,
			Category: CategoryLimitation,
			Query:    "pair",
			Feature:  "COLLATION",
			Message:  "MySQL string columns without an explicit COLLATE clause default to case-insensitive (utf8mb4_0900_ai_ci); add column/table COLLATE in DDL if binary/case-sensitive semantics apply",
			Hint:     "include explicit COLLATE clauses in DDL (or use dump-schema) so per-column case sensitivity is exact",
		})
	}
	if pa.Q1.Profile.HasFloatOrAvg || pa.Q2.Profile.HasFloatOrAvg {
		pa.Issues = append(pa.Issues, Issue{
			Code:     CodeFloatPrecisionCaveat,
			Severity: SeverityCaveat,
			Category: CategoryLimitation,
			Query:    "pair",
			Feature:  "NUMERIC_PRECISION",
			Message:  "AVG and floating-point arithmetic are modeled with exact rational reals in SMT, ignoring IEEE-754 rounding unless --strict-numeric is enabled for fixed-scale NUMERIC/DECIMAL",
			Hint:     "use --strict-numeric for fixed-scale DECIMAL/NUMERIC rounding or verify IEEE-754 float edge cases on the target DB",
		})
	}
	ufs := mergeUniqueStrings(pa.Q1.Profile.UninterpretedFuncs, pa.Q2.Profile.UninterpretedFuncs)
	if len(ufs) > 0 {
		pa.Issues = append(pa.Issues, Issue{
			Code:     CodeUninterpretedFunction,
			Severity: SeverityCaveat,
			Category: CategoryLimitation,
			Query:    "pair",
			Feature:  "UNINTERPRETED_FUNCTION",
			Message:  fmt.Sprintf("deterministic scalar functions/operators (%s) are modeled as sound uninterpreted functions: equivalence proofs are sound for identical function calls, while algebraic identities across different functions (e.g. LOWER(x) vs ILIKE) are not assumed and may yield spurious counterexamples", fmt.Sprintf("%v", ufs)),
			Hint:     "use --validate-dsn to filter spurious uninterpreted-function counterexamples against a live DB",
		})
	}

	// 7. Fast-path canonical structural identity check.
	if ir.CanonicalString(pa.Q1.IR) == ir.CanonicalString(pa.Q2.IR) {
		pa.StructurallyIdentical = true
	}

	return pa
}

func addThreshold(a, b int64) int64 {
	return a + min(b, math.MaxInt64-a)
}

func mergeUniqueStrings(a, b []string) []string {
	var out []string
	seen := make(map[string]bool, len(a)+len(b))
	for _, s := range a {
		if !seen[s] {
			seen[s] = true
			out = append(out, s)
		}
	}
	for _, s := range b {
		if !seen[s] {
			seen[s] = true
			out = append(out, s)
		}
	}
	return out
}
