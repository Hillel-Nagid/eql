package smt

import (
	"bytes"
	"encoding/json"

	"eql/pkg/dialect"
	"eql/pkg/schema"
)

// ReplayFixture is the input to a concrete replay, not another equivalence
// search. Keep parameters separate from SQL and never serialize a DSN.
type ReplayFixture struct {
	Bindings  map[string]string     `json:"bindings,omitempty"`
	Dialect   dialect.Dialect       `json:"dialect"`
	DDL       string                `json:"ddl,omitempty"`
	Schema    *schema.Schema        `json:"schema,omitempty"`
	Q1        string                `json:"q1"`
	Q2        string                `json:"q2"`
	Semantics string                `json:"semantics"`
	Tables    []CounterexampleTable `json:"tables"`
	Params    map[string]any        `json:"params"`
}

// UnmarshalJSON keeps BIGINT values above 2^53 intact, including inside arrays.
func (f *ReplayFixture) UnmarshalJSON(data []byte) error {
	type fixture ReplayFixture
	d := json.NewDecoder(bytes.NewReader(data))
	d.UseNumber()
	return d.Decode((*fixture)(f))
}
