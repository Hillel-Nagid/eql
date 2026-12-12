package ir

// ArrayInput is either a typed array parameter or a one-dimensional ARRAY
// constructor. A nil parameter with no elements denotes an empty input.
type ArrayInput struct {
	Param    *ParamRef
	Elements []Expr
}

// ArrayScan zips inputs by position, padding shorter inputs with SQL NULL.
// The optional last attribute is the one-based ordinality.
type ArrayScan struct {
	Inputs     []ArrayInput
	Ordinality bool
	Attrs      []Attr
}

func (*ArrayScan) isQuery()              {}
func (s *ArrayScan) OutputAttrs() []Attr { return s.Attrs }

func (s *ArrayScan) WalkInputs(visit func(Expr)) {
	for _, input := range s.Inputs {
		if input.Param != nil {
			visit(input.Param)
		}
		for _, el := range input.Elements {
			visit(el)
		}
	}
}
