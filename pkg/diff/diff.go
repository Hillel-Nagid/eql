// Package diff compares two SELECTs on one database snapshot. Equal means the
// supplied profiles matched on that snapshot, not universal equivalence.
package diff

import (
	"context"
	"database/sql"
	"fmt"
	"strings"
	"time"

	"eql/pkg/dialect"
	"eql/pkg/smt"
	"eql/pkg/validator"
)

type Profile struct {
	Name   string         `json:"name"`
	Params map[string]any `json:"params,omitempty"`
}

type Request struct {
	Bindings  map[string]string         `json:"bindings,omitempty"`
	Dialect   dialect.Dialect           `json:"dialect"`
	DSN       string                    `json:"dsn,omitempty"`
	Q1        string                    `json:"q1"`
	Q2        string                    `json:"q2"`
	Semantics string                    `json:"semantics,omitempty"`
	Profiles  []Profile                 `json:"profiles,omitempty"`
	Params    map[string]any            `json:"params,omitempty"`
	DDL       string                    `json:"ddl,omitempty"`
	Tables    []smt.CounterexampleTable `json:"tables,omitempty"`
	MaxRows   int                       `json:"max_rows,omitempty"`
	MaxBytes  int                       `json:"max_bytes,omitempty"`
	TimeoutMS int                       `json:"timeout_ms,omitempty"`
}

type ProfileResult struct {
	Name     string              `json:"name"`
	Equal    bool                `json:"equal"`
	Q1Rows   int                 `json:"q1_rows"`
	Q2Rows   int                 `json:"q2_rows"`
	Mismatch *validator.Mismatch `json:"mismatch,omitempty"`
}

type Result struct {
	Equal     bool            `json:"equal"`
	Semantics string          `json:"semantics"`
	Evidence  string          `json:"evidence"`
	Profiles  []ProfileResult `json:"profiles"`
	// Replay omits credentials. Without an explicit input fixture, replay
	// requires the original database snapshot; no user tables are exported.
	Replay *Request `json:"replay,omitempty"`
}

func (r *Request) normalize() error {
	if !r.Dialect.Valid() || r.DSN == "" {
		return fmt.Errorf("dialect and dsn required")
	}
	switch r.Semantics {
	case "", "bag":
		r.Semantics = "bag"
	case "ordered", "list":
		r.Semantics = "list"
	default:
		return fmt.Errorf("semantics must be bag or list")
	}
	if r.MaxRows == 0 {
		r.MaxRows = 10000
	}
	if r.MaxBytes == 0 {
		r.MaxBytes = 8 << 20
	}
	if r.TimeoutMS == 0 {
		r.TimeoutMS = 30000
	}
	if r.MaxRows < 1 || r.MaxRows > 100000 || r.MaxBytes < 1 || r.MaxBytes > 32<<20 || r.TimeoutMS < 1 || r.TimeoutMS > 300000 {
		return fmt.Errorf("limits: 1..100000 rows, 1..33554432 bytes per query, 1..300000 ms per run")
	}
	if len(r.Profiles) == 0 {
		r.Profiles = []Profile{{Name: "default", Params: r.Params}}
		r.Params = nil
	} else if r.Params != nil {
		return fmt.Errorf("supply params or profiles, not both")
	}
	if len(r.Profiles) > 100 {
		return fmt.Errorf("at most 100 profiles")
	}
	if len(r.Tables) > 0 && strings.TrimSpace(r.DDL) == "" {
		return fmt.Errorf("fixture tables require DDL")
	}
	budget := r.MaxRows
	for _, t := range r.Tables {
		budget -= len(t.Rows)
		if budget < 0 {
			return fmt.Errorf("fixture exceeds row limit")
		}
	}
	return nil
}

// Run returns an error, never equality or a mismatch, if a profile could not
// be completely executed or compared within the limits.
func Run(ctx context.Context, req Request) (Result, error) {
	if err := req.normalize(); err != nil {
		return Result{}, err
	}
	ctx, cancel := context.WithTimeout(ctx, time.Duration(req.TimeoutMS)*time.Millisecond)
	defer cancel()
	db, err := validator.Open(req.Dialect, req.DSN)
	if err != nil {
		return Result{}, err
	}
	defer db.Close()
	fixture := strings.TrimSpace(req.DDL) != ""
	result := Result{Equal: true, Semantics: req.Semantics, Evidence: "snapshot_only"}
	run := func(tx *sql.Tx) error {
		seen := make(map[string]bool)
		for i, p := range req.Profiles {
			if p.Name == "" {
				p.Name = fmt.Sprintf("profile_%d", i+1)
			}
			if seen[p.Name] {
				return fmt.Errorf("duplicate profile name %q", p.Name)
			}
			seen[p.Name] = true
			pair, err := validator.BindPairMapped(req.Dialect, req.Q1, req.Q2, p.Params, req.Bindings, fixture)
			if err != nil {
				return fmt.Errorf("profile %q: %w", p.Name, err)
			}
			sets, err := validator.QueryPair(ctx, tx, pair, req.MaxRows, req.MaxBytes)
			if err != nil {
				return fmt.Errorf("profile %q: %w", p.Name, err)
			}
			mismatch, err := validator.Compare(sets[0], sets[1], req.Semantics == "list")
			if err != nil {
				return fmt.Errorf("profile %q: %w", p.Name, err)
			}
			result.Profiles = append(result.Profiles, ProfileResult{Name: p.Name, Equal: mismatch == nil, Q1Rows: len(sets[0].Rows), Q2Rows: len(sets[1].Rows), Mismatch: mismatch})
			if mismatch != nil {
				result.Equal = false
				if result.Replay == nil {
					replay := req
					replay.DSN = ""
					replay.Profiles = nil
					result.Replay = &replay
				}
				result.Replay.Profiles = append(result.Replay.Profiles, p)
			}
		}
		return ctx.Err()
	}
	if fixture {
		result.Evidence = "fixture_only"
		err = validator.WithFixture(ctx, db, req.Dialect, req.DDL, nil, req.Tables, run)
	} else {
		// All parameter profiles, including both queries, share one snapshot.
		tx, beginErr := db.BeginTx(ctx, &sql.TxOptions{Isolation: sql.LevelRepeatableRead, ReadOnly: true})
		if beginErr != nil {
			return Result{}, beginErr
		}
		defer tx.Rollback()
		err = run(tx)
	}
	if err != nil {
		return Result{}, err
	}
	return result, nil
}
