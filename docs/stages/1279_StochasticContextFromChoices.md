# Stage 1279: StochasticContextFromChoices

**Label: PARTIAL.** Wave A under shocks: Stage 1255 derived context
generated state by state, joined with Stage 1278 general-CRRA
state-price existence.

## Declarations (10)

- `StochasticDerivedSelection` — per-state endogenous state +
  Stage 1255 selection (fields each own line/type).
- `ctxOfStochastic` — Stage 1255 `ctxOf` statewise; every field
  derived, none supplied.
- `PathwiseConsistent` — Stage 1244 `DateConsistency` in every
  state (pathwise tag).
- `stochastic_consistency` (pathwise) — per-state domain + regime
  ⇒ consistency in every state, via 1255 `ctxOf_consistency`.
- `stochastic_derived_clearing` (pathwise) — 1242 clearing
  selection at unit cost per state + 1255 identification legs
  (1174 `JointClearing`, 1155 `ClearsAt`, 1173 `Funding`).
- `expected_expenditure_pos` (in expectation) — weaker corollary
  under any law; no stationary-law claim.
- `context_from_choices_exists` (main) — 1278 clearing state
  prices + pathwise derived context. The two price objects
  (1278 state prices vs Wave A unit-cost slack price) are distinct
  and explicitly not identified.
- NEGATIVE `expected_context_not_pathwise_context` — 1192 exhibit:
  expected solvent, insolvent mass 1/2, law/pathwise false.
- NEGATIVE `recognition_gap_statewise` — 1252 ψ=1/4 gap: closing
  cash negative in the bad state at every distribution, escrow
  no rescue.
- `deterministic_regression` — constant family recovers 1255.
- `stochastic_context_witness` — non-vacuity: 1255 witness in both
  states of Fin 2 + 1278 witness economy; all main hypotheses
  discharged, pathwise consistency, positive expenditure.

## Supplied vs derived

Supplied (named): kernel/1278 economy, per-state domain membership
(successor adequacy in every reachable state — strictly stronger
than 1254's named hypothesis), per-state regimes, menu/agenda and
gate truth/metering opens from 1255/1256.
Derived: every context field per state, consistency, clearing,
identification, expected expenditure positivity.

## Corrections/deviations from design

- Design's "generated at 1278 prices" is not literally true of the
  landed objects: 1278 prices clear state-contingent consumption,
  Wave A quantities clear at unit cost. Stated plainly in header;
  identification named as future work rather than asserted.
- Imports trimmed to used modules (1278, 1255, 1192); 1248–1252,
  1256 enter through 1255's derivation and cited legs.

## Risks (CI compiles the integrated library)

- Identification-leg destructuring in `stochastic_derived_clearing`
  (component count of 1255 conclusion).
- `recognition_gap_unfundable (J := J)` section-implicit shape.
- Witness existential destructuring arity from `consistency_witness`.
- `Finset.sum_pos` witness form in `expected_expenditure_pos`.

## Stricter audit fix

New NEGATIVE: `pathwiseConsistent_fails_of_L_zero_NEGATIVE`.
Zero labour in one state breaks `PathwiseConsistent` on this model.
Old witness: same state in both states.
New witness: states differ in cash by one. Both states are on domain. Both satisfy regime.
Witness also exports failure after setting labour to zero.
Status remains PARTIAL. Per-state domain and regime remain supplied.

## Backfill pair

Check-first: the existing witness proved pathwise consistency
statewise but did not apply the main theorem
`context_from_choices_exists` by name. Added
`context_from_choices_exists_witness` (main theorem applied
by name at the distinct-states witness; clearing state
prices, pathwise consistency and pathwise clearing exported;
the two price objects remain unidentified) and
`context_from_choices_NEGATIVE_dropping_hr` (same witness
states, domain membership, floors and Stage 1278 validity;
only the named per-state regime hypothesis `hr` dropped, by
setting labour to zero; pathwise consistency fails).
Additions only; label remains PARTIAL; per-state domain and
regime remain supplied in the main theorem.
