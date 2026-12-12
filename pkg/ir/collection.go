package ir

import "eql/pkg/schema"

const (
	AggArray AggFunc = "ARRAY_AGG"
	AggJSON  AggFunc = "JSON_AGG"
	AggJSONB AggFunc = "JSONB_AGG"

	TypeArray schema.DataType = "ARRAY"
	TypeJSON  schema.DataType = "JSON"
	TypeJSONB schema.DataType = "JSONB"
)

func IsCollection(t schema.DataType) bool {
	return t == TypeArray || t == TypeJSON || t == TypeJSONB
}
