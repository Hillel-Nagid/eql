package schema

import (
	"fmt"
	"strings"

	"eql/pkg/dialect"
)

// DataType represents the normalized logical type of a column.
type DataType string

const (
	TypeInt       DataType = "INT"
	TypeFloat     DataType = "FLOAT"
	TypeBool      DataType = "BOOL"
	TypeString    DataType = "VARCHAR"
	TypeDate      DataType = "DATE"
	TypeTimestamp DataType = "TIMESTAMP"
	TypeUnknown   DataType = "UNKNOWN"
)

// Column describes a single column in a table schema.
type Column struct {
	Name      string   `json:"name"`
	Type      DataType `json:"type"`
	RawType   string   `json:"raw_type,omitempty"`
	Nullable  bool     `json:"nullable"`
	Unsigned  bool     `json:"unsigned,omitempty"`  // MySQL numeric UNSIGNED (also implied by ZEROFILL)
	BitWidth  int      `json:"bit_width,omitempty"` // e.g. 16 (SMALLINT), 32 (INT/INT4), 64 (BIGINT/INT8)
	Precision int      `json:"precision,omitempty"` // e.g. 10 for NUMERIC(10, 2)
	Scale     int      `json:"scale,omitempty"`     // e.g. 2 for NUMERIC(10, 2)
	Collation string   `json:"collation,omitempty"` // e.g. utf8mb4_bin, utf8mb4_0900_ai_ci, C, en_US.utf8
}

// IsCaseSensitive reports whether string equality on this column is case-sensitive
// under the given dialect, honoring explicit column collation and CITEXT types.
func (c Column) IsCaseSensitive(d dialect.Dialect) bool {
	return IsCollationCaseSensitive(d, c.RawType, c.Collation)
}

// IsCollationCaseSensitive resolves case sensitivity from raw SQL type and collation name.
func IsCollationCaseSensitive(d dialect.Dialect, rawType, collation string) bool {
	if col := strings.ToLower(strings.TrimSpace(collation)); col != "" {
		// Strip schema/quotes if any (e.g. pg_catalog."C").
		col = strings.Trim(col, `"'`+"`")
		if dot := strings.LastIndexByte(col, '.'); dot != -1 {
			col = strings.Trim(col[dot+1:], `"'`+"`")
		}
		if strings.HasSuffix(col, "_bin") || strings.HasSuffix(col, "_cs") ||
			strings.Contains(col, "_as_cs") || col == "binary" ||
			col == "c" || col == "posix" || col == "ucs_basic" {
			return true
		}
		if strings.HasSuffix(col, "_ci") || strings.Contains(col, "_ai_ci") ||
			strings.Contains(col, "_as_ci") || col == "citext" {
			return false
		}
	}
	u := strings.ToUpper(strings.TrimSpace(rawType))
	if u == "CITEXT" || strings.HasSuffix(u, ".CITEXT") {
		return false
	}
	return d.CaseSensitiveStrings()
}

// Table describes a relational table and its ordered columns.
type Table struct {
	Name    string   `json:"name"`
	Columns []Column `json:"columns"`
}

// ColumnByName looks up a column case-insensitively.
func (t *Table) ColumnByName(name string) (*Column, int, bool) {
	want := strings.ToLower(name)
	for i := range t.Columns {
		if strings.ToLower(t.Columns[i].Name) == want {
			return &t.Columns[i], i, true
		}
	}
	return nil, -1, false
}

// ConstraintKind categorizes supported integrity constraints (VeriEQL paper Fig. 7 + UNIQUE).
type ConstraintKind string

const (
	ConstraintPrimaryKey ConstraintKind = "primary_key"
	ConstraintUnique     ConstraintKind = "unique"
	ConstraintForeignKey ConstraintKind = "foreign_key"
	ConstraintNotNull    ConstraintKind = "not_null"
	ConstraintCheck      ConstraintKind = "check"
	ConstraintAutoInc    ConstraintKind = "auto_increment"
)

// CheckOp is a comparison or logical operator in a CHECK constraint predicate.
type CheckOp string

const (
	CheckEq      CheckOp = "="
	CheckNeq     CheckOp = "!="
	CheckLt      CheckOp = "<"
	CheckLte     CheckOp = "<="
	CheckGt      CheckOp = ">"
	CheckGte     CheckOp = ">="
	CheckIn      CheckOp = "IN"
	CheckBetween CheckOp = "BETWEEN"
	CheckAnd     CheckOp = "AND"
	CheckOr      CheckOp = "OR"
	CheckNot     CheckOp = "NOT"
	CheckIsNull  CheckOp = "IS NULL"
	CheckNotNull CheckOp = "IS NOT NULL"
)

// CheckLiteral holds a typed constant inside a CHECK constraint.
type CheckLiteral struct {
	Exact    string  `json:"exact,omitempty"` // base-ten numeric text when binary64 is not lossless
	IsInt    bool    `json:"is_int,omitempty"`
	IntVal   int64   `json:"int_val,omitempty"`
	IsFloat  bool    `json:"is_float,omitempty"`
	FloatVal float64 `json:"float_val,omitempty"`
	IsString bool    `json:"is_string,omitempty"`
	StrVal   string  `json:"str_val,omitempty"`
	IsBool   bool    `json:"is_bool,omitempty"`
	BoolVal  bool    `json:"bool_val,omitempty"`
}

// CheckExpr represents a supported CHECK predicate tree.
type CheckExpr struct {
	Op       CheckOp        `json:"op"`
	Column   string         `json:"column,omitempty"`
	OtherCol string         `json:"other_col,omitempty"`
	Literal  *CheckLiteral  `json:"literal,omitempty"`
	Literals []CheckLiteral `json:"literals,omitempty"`
	Low      *CheckLiteral  `json:"low,omitempty"`
	High     *CheckLiteral  `json:"high,omitempty"`
	Children []*CheckExpr   `json:"children,omitempty"`
}

// Constraint represents a single database integrity constraint.
type Constraint struct {
	Kind ConstraintKind `json:"kind"`
	Name string         `json:"name,omitempty"`

	Table   string   `json:"table"`
	Columns []string `json:"columns,omitempty"`

	// Foreign key target.
	RefTable   string   `json:"ref_table,omitempty"`
	RefColumns []string `json:"ref_columns,omitempty"`

	// UNIQUE NULLS NOT DISTINCT (PostgreSQL 15+).
	NullsNotDistinct bool `json:"nulls_not_distinct,omitempty"`

	// CHECK constraint predicate.
	Check *CheckExpr `json:"check,omitempty"`

	// AUTO_INCREMENT start value (defaults to 1).
	StartValue int64 `json:"start_value,omitempty"`
}

// Schema holds the relational schema and integrity constraints for verification.
type Schema struct {
	Dialect     dialect.Dialect `json:"dialect,omitempty"`
	Namespace   string          `json:"namespace,omitempty"`
	Tables      []Table         `json:"tables"`
	Constraints []Constraint    `json:"constraints,omitempty"`
}

// TableByName looks up a table case-insensitively.
func (s *Schema) TableByName(name string) (*Table, bool) {
	if s == nil {
		return nil, false
	}
	want := strings.ToLower(name)
	for i := range s.Tables {
		if strings.ToLower(s.Tables[i].Name) == want {
			return &s.Tables[i], true
		}
	}
	return nil, false
}

// IsNotNull reports whether table.col is constrained to be NOT NULL (via column metadata,
// NOT NULL constraint, or PRIMARY KEY constraint).
func (s *Schema) IsNotNull(table, col string) bool {
	if s == nil {
		return false
	}
	t, ok := s.TableByName(table)
	if ok {
		if c, _, found := t.ColumnByName(col); found && !c.Nullable {
			return true
		}
	}
	tl, cl := strings.ToLower(table), strings.ToLower(col)
	for _, con := range s.Constraints {
		if strings.ToLower(con.Table) != tl {
			continue
		}
		if con.Kind == ConstraintNotNull || con.Kind == ConstraintPrimaryKey {
			for _, cc := range con.Columns {
				if strings.ToLower(cc) == cl {
					return true
				}
			}
		}
	}
	return false
}

// HasIntegrityConstraints reports whether any integrity constraints are defined
// (either explicitly in Constraints or implicitly via non-nullable columns).
func (s *Schema) HasIntegrityConstraints() bool {
	if s == nil {
		return false
	}
	for _, con := range s.Constraints {
		if con.Kind != ConstraintAutoInc {
			return true
		}
	}
	for _, t := range s.Tables {
		for _, c := range t.Columns {
			if !c.Nullable {
				return true
			}
		}
	}
	return false
}

// Normalize ensures column Nullable flags are synchronized with PRIMARY KEY / NOT NULL
// constraints and validates table/column references in constraints.
func (s *Schema) Normalize() error {
	if s == nil {
		return nil
	}
	if s.Dialect != "" && !s.Dialect.Valid() {
		return fmt.Errorf("invalid schema dialect %q", s.Dialect)
	}
	seenTables := make(map[string]bool, len(s.Tables))
	for i := range s.Tables {
		t := &s.Tables[i]
		if t.Name == "" {
			return fmt.Errorf("schema contains table with empty name")
		}
		key := strings.ToLower(t.Name)
		if seenTables[key] {
			return fmt.Errorf("duplicate table %q in schema", t.Name)
		}
		seenTables[key] = true
		seenCols := make(map[string]bool, len(t.Columns))
		for j := range t.Columns {
			c := &t.Columns[j]
			if c.Name == "" {
				return fmt.Errorf("table %q contains column with empty name", t.Name)
			}
			ck := strings.ToLower(c.Name)
			if seenCols[ck] {
				return fmt.Errorf("duplicate column %q in table %q", c.Name, t.Name)
			}
			seenCols[ck] = true
			if c.Type == "" {
				c.Type = TypeInt
			}
		}
	}

	// Synchronize NOT NULL / PRIMARY KEY constraints with column Nullable flags.
	for _, con := range s.Constraints {
		t, ok := s.TableByName(con.Table)
		if !ok {
			return fmt.Errorf("constraint %s references unknown table %q", con.Kind, con.Table)
		}
		for _, colName := range con.Columns {
			c, _, ok := t.ColumnByName(colName)
			if !ok {
				return fmt.Errorf("constraint %s references unknown column %s.%s", con.Kind, con.Table, colName)
			}
			if con.Kind == ConstraintPrimaryKey || con.Kind == ConstraintNotNull {
				c.Nullable = false
			}
		}
		if con.Kind == ConstraintForeignKey {
			rt, ok := s.TableByName(con.RefTable)
			if !ok {
				return fmt.Errorf("foreign key on %s references unknown table %q", con.Table, con.RefTable)
			}
			if len(con.Columns) != len(con.RefColumns) || len(con.Columns) == 0 {
				return fmt.Errorf("foreign key on %s has mismatched column counts (%d vs %d)",
					con.Table, len(con.Columns), len(con.RefColumns))
			}
			for _, rc := range con.RefColumns {
				if _, _, ok := rt.ColumnByName(rc); !ok {
					return fmt.Errorf("foreign key references unknown column %s.%s", con.RefTable, rc)
				}
			}
		}
	}

	// Materialize explicit NOT NULL constraints for non-nullable columns if not already present.
	hasNN := make(map[string]bool)
	for _, con := range s.Constraints {
		if con.Kind == ConstraintNotNull {
			for _, col := range con.Columns {
				hasNN[strings.ToLower(con.Table)+"."+strings.ToLower(col)] = true
			}
		}
	}
	for _, t := range s.Tables {
		for _, c := range t.Columns {
			if !c.Nullable {
				k := strings.ToLower(t.Name) + "." + strings.ToLower(c.Name)
				if !hasNN[k] {
					s.Constraints = append(s.Constraints, Constraint{
						Kind:    ConstraintNotNull,
						Table:   t.Name,
						Columns: []string{c.Name},
					})
					hasNN[k] = true
				}
			}
		}
	}
	return nil
}

// NormalizeSQLType maps a raw MySQL/PostgreSQL type name to a DataType.
func NormalizeSQLType(raw string) DataType {
	u := strings.ToUpper(strings.TrimSpace(raw))
	if idx := strings.IndexByte(u, '('); idx != -1 {
		u = strings.TrimSpace(u[:idx])
	}
	// Strip schema qualifier like pg_catalog.int4.
	if dot := strings.LastIndexByte(u, '.'); dot != -1 {
		u = u[dot+1:]
	}
	u = strings.TrimSuffix(u, " ZEROFILL")
	u = strings.TrimSuffix(u, " UNSIGNED")
	u = strings.TrimSuffix(u, " SIGNED")

	switch u {
	case "INT", "INTEGER", "INT2", "INT4", "INT8", "SMALLINT", "TINYINT", "MEDIUMINT", "BIGINT",
		"SERIAL", "SMALLSERIAL", "BIGSERIAL", "SERIAL2", "SERIAL4", "SERIAL8":
		return TypeInt
	case "FLOAT", "FLOAT4", "FLOAT8", "DOUBLE", "DOUBLE PRECISION", "REAL", "DECIMAL", "NUMERIC", "DEC", "FIXED":
		return TypeFloat
	case "BOOL", "BOOLEAN", "BIT":
		return TypeBool
	case "CHAR", "CHARACTER", "VARCHAR", "CHARACTER VARYING", "TEXT", "TINYTEXT", "MEDIUMTEXT", "LONGTEXT",
		"BPCHAR", "NAME", "UUID", "ENUM", "SET", "NVARCHAR", "NCHAR", "CITEXT":
		return TypeString
	case "DATE":
		return TypeDate
	case "TIMESTAMP", "TIMESTAMPTZ", "TIMESTAMP WITH TIME ZONE", "TIMESTAMP WITHOUT TIME ZONE", "DATETIME", "TIME", "TIMETZ":
		return TypeTimestamp
	default:
		return TypeUnknown
	}
}

// ParseNumericSpec extracts integer bit width (16/32/64) or DECIMAL/NUMERIC (precision, scale)
// from a raw SQL type string such as "INT4", "SMALLINT", "BIGINT", or "NUMERIC(10, 2)".
func ParseNumericSpec(raw string) (bitWidth, precision, scale int) {
	u := strings.ToUpper(strings.TrimSpace(raw))
	base := u
	args := ""
	if idx := strings.IndexByte(u, '('); idx != -1 {
		base = strings.TrimSpace(u[:idx])
		if closeIdx := strings.IndexByte(u[idx+1:], ')'); closeIdx != -1 {
			args = u[idx+1 : idx+1+closeIdx]
		}
	}
	if dot := strings.LastIndexByte(base, '.'); dot != -1 {
		base = base[dot+1:]
	}
	base = strings.TrimSuffix(base, " ZEROFILL")
	base = strings.TrimSuffix(base, " UNSIGNED")
	base = strings.TrimSuffix(base, " SIGNED")

	switch base {
	case "TINYINT":
		bitWidth = 8
	case "SMALLINT", "INT2", "SMALLSERIAL", "SERIAL2":
		bitWidth = 16
	case "MEDIUMINT":
		bitWidth = 24
	case "INT", "INTEGER", "INT4", "SERIAL", "SERIAL4":
		bitWidth = 32
	case "BIGINT", "INT8", "BIGSERIAL", "SERIAL8":
		bitWidth = 64
	case "NUMERIC", "DECIMAL", "DEC", "FIXED":
		if args != "" {
			parts := strings.Split(args, ",")
			if len(parts) >= 1 {
				fmt.Sscanf(strings.TrimSpace(parts[0]), "%d", &precision)
			}
			if len(parts) >= 2 {
				fmt.Sscanf(strings.TrimSpace(parts[1]), "%d", &scale)
			}
		}
	}
	return bitWidth, precision, scale
}
