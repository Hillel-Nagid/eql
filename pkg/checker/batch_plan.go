package checker

import (
	"fmt"
	"regexp"
	"strings"

	"eql/pkg/dialect"
	"eql/pkg/frontend"
	"eql/pkg/ir"
	"eql/pkg/schema"
	"eql/pkg/validator"
)

type batchPlan struct {
	BatchRequest
	check                     Request
	parents, item, batch      string
	keyRefs, join             string
	values                    []string
	itemOrdered, batchOrdered bool
}

func (p *batchPlan) problem(query string, err error) *Result {
	r := p.invalid(query, err.Error())
	return &r
}

func (p *batchPlan) analyze(name, sql string) (*frontend.SingleAnalysis, *Result) {
	a := frontend.AnalyzeSingle(p.Dialect, name, sql, p.check.Schema)
	if a.HasBlocking() || a.IR == nil {
		if len(a.Issues) == 0 {
			return nil, p.problem(name, fmt.Errorf("%s failed static analysis", name))
		}
		r := p.blocked(a.Issues)
		return nil, &r
	}
	return a, nil
}

// Only simple identifiers are interpolated. Keep quoted keywords valid when
// referring to output aliases or parent columns in generated SQL.
func (p *batchPlan) quote(name string) string {
	if p.Dialect == dialect.MySQL {
		return "`" + strings.ReplaceAll(name, "`", "``") + "`"
	}
	return `"` + strings.ReplaceAll(name, `"`, `""`) + `"`
}

func (p *batchPlan) prepare() *Result {
	var columns, keyCols, refs, joins []string
	var fields []BatchParentAttribute
	items, filters := map[string]string{}, map[string]string{}
	batchKeys := map[string]bool{}
	add := func(bindings map[string]string, spec, expr string) error {
		id, err := batchParamID(p.Dialect, spec)
		if err != nil {
			return err
		}
		if _, exists := bindings[id]; exists {
			return fmt.Errorf("duplicate binding for parameter %s", spec)
		}
		bindings[id] = expr
		return nil
	}
	for _, k := range p.ParentKeys {
		fields = append(fields, BatchParentAttribute{k.Column, k.Param, k.Type, k.Nullable})
		col := p.quote(k.Column)
		keyCols = append(keyCols, col)
		ref := "_eql_b." + p.quote(k.BatchKeyColumn)
		if batchKeys[strings.ToLower(k.BatchKeyColumn)] {
			return p.problem("batch", fmt.Errorf("duplicate batch key %q", k.BatchKeyColumn))
		}
		batchKeys[strings.ToLower(k.BatchKeyColumn)] = true
		refs = append(refs, ref)
		// Group lookup is NULL-safe. The original SQL predicates (including
		// IN/ANY) retain ordinary three-valued equality semantics.
		op := " IS NOT DISTINCT FROM "
		if p.Dialect == dialect.MySQL {
			op = " <=> "
		}
		joins = append(joins, "_eql_p."+col+op+ref)
		if k.BatchParam != "" {
			if err := add(filters, k.BatchParam, col); err != nil {
				return p.problem("q_batch", err)
			}
		}
	}
	p.join = strings.Join(joins, " AND ")
	p.keyRefs = strings.Join(refs, ", ")
	if p.BatchParam != "" {
		if err := add(filters, p.BatchParam, strings.Join(keyCols, ", ")); err != nil {
			return p.problem("q_batch", err)
		}
	}
	fields = append(fields, p.ParentAttributes...)
	seen := map[string]bool{}
	for _, field := range fields {
		name := strings.ToLower(field.Column)
		if !batchIdent.MatchString(name) || seen[name] || strings.HasPrefix(name, "_eql_") {
			return p.problem("batch", fmt.Errorf("invalid, repeated or reserved parent column %q", field.Column))
		}
		seen[name] = true
		col := p.quote(field.Column)
		columns = append(columns, "_eql_src."+col)
		if err := add(items, field.Param, "_eql_p."+col); err != nil {
			return p.problem("q_per_item", err)
		}
	}
	var err error
	p.item, err = bindBatchSQL(p.Dialect, p.QPerItem, items, false)
	if err != nil {
		return p.problem("q_per_item", err)
	}
	// A WITH clause introduces a fresh scope. Nest it one level below
	// LATERAL so the outer parent remains visible to its CTE definitions.
	itemTokens, err := batchTokens(p.Dialect, p.item)
	if err != nil {
		return p.problem("q_per_item", err)
	}
	wrappedItem := len(itemTokens) > 0 && strings.EqualFold(itemTokens[0].text, "WITH")
	if wrappedItem {
		p.item = "SELECT * FROM (" + p.item + ") AS _eql_item_cte"
	}
	p.batch, err = bindBatchSQL(p.Dialect, p.QBatch, filters, true)
	if err != nil {
		return p.problem("q_batch", err)
	}
	source := virtualParentsTable
	if p.ParentQuery != "" {
		// The parent fetch is a separate call. Its positional arguments are
		// independent of the child query's; named arguments are shared.
		sql, err := bindBatchScope(p.Dialect, p.ParentQuery, nil, false, "_eql_parent_pos")
		if err != nil {
			return p.problem("parent_query", err)
		}
		source = "(" + sql + ")"
	} else if err := p.virtualParents(fields); err != nil {
		return p.problem("batch", err)
	}
	// Include every correlated attribute in the lifted observation. Otherwise
	// the bag comparison could exchange children between same-key parents.
	parentSQL := func(cols []string) string {
		return "WITH _eql_keys AS (SELECT " + strings.Join(cols, ", ") + " FROM " + source + " AS _eql_src) "
	}
	p.parents = parentSQL(columns)
	parents, problem := p.analyze("parent_query", p.parents+"SELECT * FROM _eql_keys")
	if problem != nil {
		return problem
	}
	for i, field := range fields {
		if field.Type != "" && schema.NormalizeSQLType(field.Type) != parents.IR.OutputAttrs()[i].Type {
			return p.problem("parent_query", fmt.Errorf("parent column %s does not have the declared type %s", field.Column, field.Type))
		}
	}
	batch, problem := p.analyze("q_batch", p.parents+p.batchSQL())
	if problem != nil {
		return problem
	}
	attrs := batch.IR.OutputAttrs()
	outputs := make(map[string]ir.Attr)
	for _, a := range attrs {
		name := strings.ToLower(a.Name)
		if _, dup := outputs[name]; dup || strings.HasPrefix(name, "_eql_") {
			return p.problem("q_batch", fmt.Errorf("duplicate or reserved output %q; supply distinct aliases", a.Name))
		}
		outputs[name] = a
		if !batchKeys[name] {
			p.values = append(p.values, "_eql_b."+p.quote(a.Name))
		}
	}
	for i, k := range p.ParentKeys {
		b, found := outputs[strings.ToLower(k.BatchKeyColumn)]
		if !found {
			return p.problem("q_batch", fmt.Errorf("batch_key_column %q not found in q_batch output", k.BatchKeyColumn))
		}
		parentType := parents.IR.OutputAttrs()[i].Type
		if b.Type != parentType && b.Type != schema.TypeUnknown && parentType != schema.TypeUnknown {
			return p.problem("q_batch", fmt.Errorf("batch key %s has type %s; expected %s", k.BatchKeyColumn, b.Type, parentType))
		}
	}
	if p.ItemMode == BatchModeScalarValue && len(p.values) != 1 {
		return p.problem("q_batch", fmt.Errorf("scalar_value expects exactly one value besides the batch keys"))
	}
	p.batchOrdered = ir.HasTopLevelOrder(batchOperand(batch.IR))
	item, problem := p.analyze("q_per_item", p.parents+"SELECT _eql_i.* FROM _eql_keys AS _eql_p JOIN LATERAL ("+p.item+") AS _eql_i ON TRUE")
	if problem != nil {
		return problem
	}
	if p.ItemMode != BatchModeExistsBool && len(item.IR.OutputAttrs()) != len(p.values) {
		return p.problem("q_per_item", fmt.Errorf("q_per_item projects %d columns but q_batch has %d non-key outputs", len(item.IR.OutputAttrs()), len(p.values)))
	}
	inner := batchOperand(item.IR)
	if wrappedItem {
		inner = batchOperand(inner)
	}
	p.itemOrdered = ir.HasTopLevelOrder(inner)
	if p.ItemMode == BatchModeFirstRow && ir.HasTopLevelLimit(inner) && !p.itemOrdered {
		return p.problem("q_per_item", fmt.Errorf("first_row with LIMIT requires ORDER BY"))
	}
	if problem := p.prepareConsumption(); problem != nil {
		return problem
	}
	if p.ChunkSize > 0 || p.Ordered || p.ItemMode == BatchModeFirstRow || p.ItemMode == BatchModeScalarValue {
		p.parents = parentSQL(append(columns, "ROW_NUMBER() OVER () AS _eql_id"))
	}
	return nil
}

func batchOperand(q ir.Query) ir.Query {
	// Inspect only the wrapped operand, not any ORDER BY in the parent query,
	// a nested subquery or a window.
	if with, ok := q.(*ir.With); ok {
		q = with.Main
	}
	proj, ok := q.(*ir.Project)
	if !ok {
		return nil
	}
	q = proj.Input
	if join, ok := q.(*ir.Join); ok {
		q = join.Right
	}
	if sub, ok := q.(*ir.Rename); ok {
		return sub.Input
	}
	return nil
}

func (p *batchPlan) batchSQL() string {
	return "SELECT * FROM (" + p.batch + ") AS _eql_raw"
}

var parentSQLType = regexp.MustCompile(`(?i)^[a-z][a-z0-9_ ]*(?:\(\s*[0-9]+\s*(?:,\s*[0-9]+\s*)?\))?$`)

func (p *batchPlan) virtualParents(fields []BatchParentAttribute) error {
	s := p.check.Schema
	if _, exists := s.TableByName(virtualParentsTable); exists {
		return fmt.Errorf("reserved table name %s", virtualParentsTable)
	}
	table := schema.Table{Name: virtualParentsTable}
	var keys []string
	nullable := false
	for i, f := range fields {
		raw := strings.TrimSpace(f.Type)
		if i < len(p.ParentKeys) {
			keys = append(keys, f.Column)
			nullable = nullable || f.Nullable
			if raw == "" {
				raw = "BIGINT" // provisional type for the inference probe below
			}
		}
		tp := schema.NormalizeSQLType(raw)
		if tp == schema.TypeUnknown || !parentSQLType.MatchString(raw) {
			return fmt.Errorf("missing or unsupported parent type %q for %s", raw, f.Column)
		}
		bw, prec, scale := schema.ParseNumericSpec(raw)
		table.Columns = append(table.Columns, schema.Column{Name: f.Column, RawType: raw, Type: tp,
			Nullable: f.Nullable, BitWidth: bw, Precision: prec, Scale: scale})
	}
	aug := &schema.Schema{Tables: append([]schema.Table(nil), s.Tables...), Constraints: append([]schema.Constraint(nil), s.Constraints...)}
	aug.Tables = append(aug.Tables, table)
	if p.ParentUnique == nil || *p.ParentUnique {
		kind := schema.ConstraintPrimaryKey
		if nullable {
			kind = schema.ConstraintUnique
		}
		// The application groups NULL keys together, so a unique parent-key
		// contract must use the same equality as the lookup.
		aug.Constraints = append(aug.Constraints, schema.Constraint{Kind: kind, Table: table.Name, Columns: keys, NullsNotDistinct: nullable})
	}
	probe := frontend.AnalyzeSingle(p.Dialect, "q_batch", "WITH _eql_keys AS (SELECT * FROM "+table.Name+") "+p.batchSQL(), aug)
	if probe.IR != nil {
		for i, k := range p.ParentKeys {
			if strings.TrimSpace(k.Type) != "" {
				continue
			}
			for _, a := range probe.IR.OutputAttrs() {
				if !strings.EqualFold(a.Name, k.BatchKeyColumn) {
					continue
				}
				raw := map[schema.DataType]string{
					schema.TypeInt: "BIGINT", schema.TypeString: "VARCHAR(255)", schema.TypeFloat: "DOUBLE PRECISION",
					schema.TypeBool: "BOOLEAN", schema.TypeDate: "DATE", schema.TypeTimestamp: "TIMESTAMP",
				}[a.Type]
				if raw != "" {
					c := &table.Columns[i]
					c.Type, c.RawType = a.Type, raw
					c.BitWidth, c.Precision, c.Scale = schema.ParseNumericSpec(raw)
				}
			}
		}
	}
	p.check.Schema = aug
	if strings.TrimSpace(p.DDL) != "" {
		p.check.DDL = strings.TrimRight(p.DDL, "; \t\r\n") + ";\n" + validator.SynthesizeDDL(p.Dialect, &schema.Schema{Tables: []schema.Table{table}})
	}
	return aug.Normalize()
}
