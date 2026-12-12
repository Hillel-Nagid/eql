package schema

import (
	"fmt"
	"slices"
	"strings"

	"eql/pkg/dialect"
)

// Keep disabled constraints until the end of a migration: VALIDATE or
// ENFORCED may make them usable again. Never expose them to the verifier.
type ddlConstraint struct {
	Constraint
	disabled    bool
	unvalidated bool
}

type ddlState struct {
	Schema
	keys     []ddlConstraint
	warnings []string
}

func (s *ddlState) warn(format string, args ...any) {
	s.warnings = append(s.warnings, fmt.Sprintf(format, args...))
}

// The verifier has a single table namespace. Reject mixed namespaces rather
// than applying a constraint, index, or ALTER to a same-named local table.
func (s *ddlState) scope(ns string) error {
	if ns == "" {
		return nil
	}
	if s.Namespace != "" && s.Namespace != ns {
		return fmt.Errorf("multiple schemas %q and %q in DDL: provide one schema at a time", s.Namespace, ns)
	}
	s.Namespace = ns
	return nil
}

func (s *ddlState) add(c Constraint) *ddlConstraint {
	if c.Name == "" {
		switch s.Dialect {
		case dialect.Postgres:
			prefix := c.Table + "_"
			switch c.Kind {
			case ConstraintPrimaryKey:
				c.Name = prefix + "pkey"
			case ConstraintUnique, ConstraintForeignKey, ConstraintNotNull:
				suffix := map[ConstraintKind]string{ConstraintUnique: "key", ConstraintForeignKey: "fkey", ConstraintNotNull: "not_null"}
				c.Name = prefix + strings.Join(c.Columns, "_") + "_" + suffix[c.Kind]
			case ConstraintCheck:
				if c.Check.Column != "" && c.Check.OtherCol == "" {
					prefix += c.Check.Column + "_"
				}
				c.Name = prefix + "check"
			}
		case dialect.MySQL:
			switch c.Kind {
			case ConstraintPrimaryKey:
				c.Name = "PRIMARY"
			case ConstraintUnique:
				c.Name = c.Columns[0]
			case ConstraintCheck, ConstraintForeignKey:
				n := 1
				for _, k := range s.keys {
					if k.Table == c.Table && k.Kind == c.Kind {
						n++
					}
				}
				label := "chk"
				if c.Kind == ConstraintForeignKey {
					label = "ibfk"
				}
				c.Name = fmt.Sprintf("%s_%s_%d", c.Table, label, n)
			}
		}
	}
	s.keys = append(s.keys, ddlConstraint{Constraint: c})
	return &s.keys[len(s.keys)-1]
}

func (s *ddlState) finish() (*Schema, []string, error) {
	for _, k := range s.keys {
		if k.disabled || k.unvalidated {
			s.warn("ignored NOT ENFORCED / NOT VALID constraint %q on %s", k.Name, k.Table)
			continue
		}
		if k.Kind == ConstraintForeignKey && len(k.RefColumns) == 0 {
			for _, pk := range s.keys {
				if pk.Kind == ConstraintPrimaryKey && pk.Table == k.RefTable {
					k.RefColumns = slices.Clone(pk.Columns)
					break
				}
			}
			if len(k.RefColumns) == 0 {
				s.warn("skipped foreign key %q: no primary key for %s", k.Name, k.RefTable)
				continue
			}
		}
		s.Constraints = append(s.Constraints, k.Constraint)
	}
	if err := s.Normalize(); err != nil {
		return nil, s.warnings, err
	}
	return &s.Schema, s.warnings, nil
}

func (s *ddlState) dropTable(name string) {
	s.Tables = slices.DeleteFunc(s.Tables, func(t Table) bool { return t.Name == name })
	s.keys = slices.DeleteFunc(s.keys, func(k ddlConstraint) bool {
		return k.Table == name || k.RefTable == name
	})
}

func (s *ddlState) renameTable(old, name string) {
	if tbl, ok := s.TableByName(old); ok {
		tbl.Name = name
	}
	for i := range s.keys {
		k := &s.keys[i]
		if k.Table == old {
			k.Table = name
		}
		if k.RefTable == old {
			k.RefTable = name
		}
	}
}

func checkColumns(c *CheckExpr, visit func(*string)) {
	if c == nil {
		return
	}
	if c.Column != "" {
		visit(&c.Column)
	}
	if c.OtherCol != "" {
		visit(&c.OtherCol)
	}
	for _, child := range c.Children {
		checkColumns(child, visit)
	}
}

// Changing a column must update both sides of FKs, including self references.
// An empty new name means DROP COLUMN.
func (s *ddlState) changeColumn(tbl *Table, old, name string) {
	col, idx, ok := tbl.ColumnByName(old)
	if !ok {
		return
	}
	if name == "" {
		tbl.Columns = slices.Delete(tbl.Columns, idx, idx+1)
	} else {
		col.Name = name
	}
	for i := range s.keys {
		k := &s.keys[i]
		touched := false
		visit := func(v *string) {
			if strings.EqualFold(*v, old) {
				touched = true
				*v = name
			}
		}
		if k.Table == tbl.Name {
			for j := range k.Columns {
				visit(&k.Columns[j])
			}
			checkColumns(k.Check, visit)
		}
		if k.RefTable == tbl.Name {
			for j := range k.RefColumns {
				visit(&k.RefColumns[j])
			}
		}
		if name == "" && touched {
			// MySQL shortens composite indexes. PostgreSQL drops the index.
			if s.Dialect == dialect.MySQL && len(k.Columns) > 1 && (k.Kind == ConstraintUnique || k.Kind == ConstraintPrimaryKey) {
				k.Columns = slices.DeleteFunc(k.Columns, func(v string) bool { return v == "" })
			} else {
				k.Kind = ""
			}
		}
	}
	s.keys = slices.DeleteFunc(s.keys, func(k ddlConstraint) bool { return k.Kind == "" })
}

func (s *ddlState) dropColumnConstraint(table, col string, kind ConstraintKind) {
	s.keys = slices.DeleteFunc(s.keys, func(k ddlConstraint) bool {
		return k.Table == table && k.Kind == kind && len(k.Columns) == 1 && strings.EqualFold(k.Columns[0], col)
	})
}

// A blank table matches a PostgreSQL schema-wide index name.
func (s *ddlState) named(table, name string, kind ConstraintKind) *ddlConstraint {
	for i := range s.keys {
		k := &s.keys[i]
		if table != "" && k.Table != table || kind != "" && kind != k.Kind {
			continue
		}
		if name == k.Name || s.Dialect == dialect.MySQL && strings.EqualFold(name, k.Name) {
			return k
		}
	}
	return nil
}

func (s *ddlState) dropKey(table, name string, kind ConstraintKind, cascade bool) {
	k := s.named(table, name, kind)
	if k == nil {
		return
	}
	drop := *k
	// Dropping a primary key does not drop the NOT NULL attributes it
	// installed. Keep them unless a subsequent migration drops them too.
	if drop.Kind == ConstraintPrimaryKey {
		for _, name := range drop.Columns {
			if !slices.ContainsFunc(s.keys, func(key ddlConstraint) bool {
				return key.Table == drop.Table && key.Kind == ConstraintNotNull && slices.Contains(key.Columns, name)
			}) {
				s.add(Constraint{Table: drop.Table, Kind: ConstraintNotNull, Columns: []string{name}})
			}
		}
	}
	if drop.Kind == ConstraintNotNull {
		if t, ok := s.TableByName(table); ok {
			if col, _, ok := t.ColumnByName(drop.Columns[0]); ok {
				col.Nullable = true
			}
		}
	}
	s.keys = slices.DeleteFunc(s.keys, func(other ddlConstraint) bool {
		if other.Table == drop.Table && other.Kind == drop.Kind && other.Name == drop.Name {
			return true
		}
		if !cascade || other.RefTable != drop.Table || drop.Kind != ConstraintPrimaryKey && drop.Kind != ConstraintUnique {
			return false
		}
		if len(other.RefColumns) == 0 {
			return drop.Kind == ConstraintPrimaryKey
		}
		if len(other.RefColumns) != len(drop.Columns) {
			return false
		}
		for _, c := range drop.Columns {
			if !slices.Contains(other.RefColumns, c) {
				return false
			}
		}
		return true
	})
}
