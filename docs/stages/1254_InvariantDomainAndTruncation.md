# Stage 1254 — InvariantDomainAndTruncation

**Label: PARTIAL.** 27 declarations, `#print axioms` on each. Draft,
compiled in the library; CI compiles the integrated library. Manifest, lakefile and
axiom-log entries follow CI confirmation.

## Objective

The domain on which Stages 1248–1253 generate the consistency
conditions: invariant under the joined successor construction, with
truncation caps derived from domain bounds and the terminal floor as
domain membership. Repairs Stage 1247's vacuity finding
constructively — consistency is derived on `InvariantStates`, not
quantified over all feasible states.

## Definitions

- `DomainBounds`: `Kmin/Kmax/Kcmin/Kcmax/cashMin/reserveMin`, each
  field own line/type. Bounds are parameters with named inequalities,
  not magic numbers.
- `labourOf`: mass-weighted aggregate of stored hours (Stage 1248's
  fixed-point quantity, Stage 1237's aggregation).
- `Adequate`: Stage 1250 slack-regime condition,
  `Cstar … (labourOf) (unitCost) ≤ Kc`.
- `InvariantStates par menu b`: stock bounds, adequacy, share
  simplex, dated cash/reserve floors with reserve inside cash,
  non-negative escrow, constitution/access in the Stage 1253 menu
  with Stage 1238 `GovRanges`, budget/book coherence, positive
  saving fractions. State type is Stage 1252 `EndogenousState`.

## Theorems

1. `domain_nonempty_witness` — explicit instance (two types, unit
   stocks, `Cstar = 1/4 ≤ 1`, singleton menu, bounds all unit/zero)
   in the domain. General-parameter nonemptiness not claimed.
2. `successor_preserves_domain` — joined successor (`StepWith` +
   Stage 1252 `stepStocks` + Stage 1253 `ruleSuccessor`) preserves
   every clause at: investment intervals
   `invG ∈ [δ·Kmin, δ·Kmax]`, `invC ∈ [outflow·Kcmin, outflow·Kcmax]`
   (Stage 1251 fundable form; lower compute bound is the replacement
   lower bound), Stage 1252 solvency conditions plus floor
   conditions, menu-range hypothesis. Shares via many-saver
   `step_simplex` at either rule (`votedRule` bounds cited).
3. `truncationOf` / `truncation_derived` — caps from bounds, price
   box degenerate at unit cost (Stage 1247 degeneracy + Stage 1250
   price identification), domain states Stage 1238 feasible at the
   derived truncation, fundable-interval equivalence at domain caps
   (Stage 1251 `fundable_interval`).
4. `terminal_floor` — capacity/cash/reserve floors, non-negative
   Stage 1246 `viabilitySlack` under the budget/stocks
   identification, Stage 1156 `viable_iff_cumulative` in quantified
   form.
5. `domain_not_attracting` (NEGATIVE) — Stage 1238
   `feasible_not_viable` transported: feasible stepping paths fall
   below any positive `Kcmin`; Stage 1185 `clearing_not_stability`
   two-cycle non-convergence. Basin question open.
6. `return_regime_not_in_domain` (NEGATIVE) — Stage 1251
   `equalisation_not_persistent` restated: no return clause enters
   the domain.
7. `domain_regressions` — Stage 1175 `stationary_unique` (stationary
   stocks in domain pinned by parameters); Stage 1190
   `band_invariant_compute` as compute bound pair in path form.

## Corrections / deviations from the design sketch

- **Successor adequacy is a named hypothesis, not derived.**
  Replacement investment preserves the compute floor, but successor
  `Cstar` depends on successor `K` and labour; no landed stage
  bounds it by current demand. Flagged in module header, theorem
  doc and here. This is the one clause without a preservation proof,
  recorded rather than hidden.
- **Return regime excluded from the domain** (design anticipated
  this): Stage 1251 non-persistence means no preservation proof
  exists; Stage 1255 carries it per-date.
- **Witness is not the Stage 1186 aggregates**: adequacy fails at
  those numbers (`Cstar ≈ 4.76 > Kc = 4`), so an explicit small
  instance is used instead, per the design's alternative.
- Hours-derived-form, register-coherence and financeability clauses
  from the design sketch are not domain clauses: hours form is a
  Stage 1248/1255 selection property, register slice generation is
  the Stage 1252 interface field, financeability is a Stage
  1252/1255 inequality. Including them without preservation proofs
  would violate the design's own clause discipline.
- Kernel membership (Stage 1204) is not restated: its state type
  differs; the slack/cumulative forms are the terminal floor here.

## Supplied vs derived

Supplied: bounds and bound inequalities, menu, initial state in
domain, successor adequacy, per-date interval/solvency conditions,
budget solvency path clause in `truncation_derived`, budget/stocks
identification in `terminal_floor`. Derived: preservation,
truncation, feasibility, terminal floor, non-attraction transport.

## Risks for CI

- Parent-field dot notation (`s.K`, `s.x`, …) through
  `EndogenousState` inheritance and anonymous-constructor flattening
  in the witness (nested `DynamicState` + `DatedStocks`).
- Witness adequacy `norm_num` with rpow (`Cstar`/`base` unfolding,
  `unitCost` sum over `Fin 1`).
- `nlinarith` stock-bound closings; `simp only [stepStocks]`
  projection reduction for cash/reserve floors.
- `menu_successor_valid` component indices and `GovRanges (I := I)`
  instance form; `viable_iff_cumulative` implicit budget/clearing
  unification from the goal; `PriceBox` singleton ext/simp.
- Unused-import lint: `EndogenousLabourAndHours` and
  `OperatorSupplyAttainability` are cited in prose (labour/adequacy
  provenance) but maybe not by qualified name in proof terms.

## Stricter audit fix

`successor_preserves_domain_witness` keeps every hypothesis. `successor_cashfloor_necessary` drops only the cash floor. Successor cash is five against floor six. Status remains PARTIAL.

## Backfill check

Pair already present: `successor_preserves_domain_witness` applies the headline by name and `successor_cashfloor_necessary` drops only the cash floor. No formal change in this round. Corrected count: 27 axiom-printed declarations (13 theorems), superseding the earlier 12. Not compiled in this round; CI is the verdict. Status remains PARTIAL.
