# Stage 1271 — FiniteToInfinite

**Label: PARTIAL.** Integrated in v2.31, compiled in the library; CI compiles the integrated library.
Manifest, lakefile and axiom-log entries follow CI confirmation.

## Objective

The family of finite endogenous equilibria (Stage 1256) is coherent and
converges, in product topology on a named projection, to an
infinite-horizon derived-clearing path — under a named selection rule,
with the failure without one exhibited.

## Interface difference from design, recorded

Stage 1270 `GovernedEconomyFinite` has not landed at drafting time.
This stage is built on the landed Stage 1256 form (fixed menu, derived
context `ctxOf`, good-set closure). Governed-family coherence under
amendment backward induction is not claimed: backward induction depends
on remaining horizon, and `selection_dependence` exhibits the channel
through which that dependence breaks coherence. Infinite-horizon
governance remains Milestone 7.

## Declarations (15)

- `StateProjection`, `projState` — (K, Kc, x, ℓ, constitution, access,
  serviceable, cash, reserve). Excluded and claimed nowhere: path-valued
  budget/book, append-only history, receivables, escrow, dispute record.
- `SelectionRule`, `selection_rule_exists` — rule as data; existence by
  dependent choice on good-set closure; uniqueness not claimed.
- `canonicalState`, `canonical_path` — iterated path stays good/in
  domain with regime, literal `DateConsistency`, clearing at unit cost,
  derived steps.
- `InfiniteEndogenousEquilibrium` — no terminal field, no context field.
- `finite_family_coherent` (headline) — canonical finite equilibria agree
  on state, selection and projection up to `min T T'` (in fact everywhere:
  horizon never enters the construction; mechanism stated).
- `finite_to_infinite_limit` — componentwise fixed-date convergence
  (K, Kc, cash, reserve, x, ℓ, serviceable; function components in product
  topology) to the infinite equilibrium; finite members restrict it on
  the projection (`iff_finite` form).
- `infinite_restricts_finite`, `limit_identification` — restriction to
  every horizon; price constant at unit cost (slack regime, stated);
  per-date consistency and clearing; 1174/1155/1173 tuple inherited via
  Stage 1256 `endogenous_identification`, multiplicity retained (1245).
- `selection_dependence` (NEGATIVE) — two good successors with different
  projections give two horizon-one equilibria from one initial state
  differing at date one. Coherence is conditional, not automatic.
- `zero_filling_not_uniform` (NEGATIVE) — pointwise convergence without
  uniform convergence (Stage 1020 `HorizonLimit.not_uniform` phenomenon,
  elementary form).
- `infinite_existence_uniqueness_scope` — existence from every good
  initial state; uniqueness only within one rule, contrast Stage 1021
  `InfiniteEquilibrium.unique` (function recursion there, relation here).
- `finite_to_infinite_witness` — non-vacuity, below.

## Non-vacuity witness

The Stage 1256 stationary witness instance (one type/input/operator,
unit stocks K = Kc = 1) satisfies validity, closed good set, initial
good state and positive floors, extracted from
`EndogenousFiniteHorizonExistence.equilibrium_witness`; coherence and
the infinite limit are proved there, infinite price unit cost every date.

## Supplied / derived

Supplied: parameters with validity, menu, domain bounds with positive
floors, closed good set, selection rule, initial good state.
Derived: canonical path, coherent family, infinite object, convergence,
identification, uniqueness scope.

## Regression gap, named

Stage 1021 `InfEq` is not recovered: supplied constant saving share,
fixed incomes, no compute sector, and no exact identification map from
the derived context is proved in any landed stage. Regression is to the
Stage 1020 form (coherence, eventual constancy, non-uniformity) only.

## Built on

1256 (finite existence, good set, witness), 1255 (`ctxOf`, regime,
consistency, clearing), 1254 (domain), 1245 (fibres), 1020 (coherence /
non-uniformity forms), 1021 (uniqueness contrast).

## Not claimed

Coherence of arbitrary finite equilibria; horizon-independence of
backward induction; convergence of excluded components; uniform
convergence; price discovery away from unit cost; welfare optimality.

## Risks for CI

- Structure-inheritance field access (`s.constitution`, `s.access`,
  `s.K`) through `EndogenousState extends DynamicState` in `projState`
  and convergence components.
- Anonymous-constructor flattening for `EndogenousEquilibrium` /
  `InfiniteEndogenousEquilibrium` / `SelectionRule` exhibits.
- `canonicalState` unfolding (`show rule.nextOf^[t+1] s0 = …`) and
  `Function.iterate_succ_apply` matching.
- `tendsto_const_nhds` unification for function-valued components
  (x, ℓ, serviceable) in product topology.
- `selection_dependence` if-then-else state: `simp` closings for
  domain/regime/step fields at t = 0, 1.
- `equilibrium_witness` destructuring component count (13 legs).
- Unused-import lint: `HorizonLimit` cited in prose/NEGATIVE form only,
  no qualified-name use — may need removal if lint fires.

## Stricter audit fix

`selection_rule_exists` no longer uses an exists True form.
It exports regime, step and good successor fields.
`selection_dependence` exports both date-one states.
`selection_dependence_cash_witness` inhabits the NEGATIVE.
One successor rests. One successor gains one unit of cash.
Cash and projection differ at date one.
Status remains PARTIAL.

## Backfill check (witness + NEGATIVE pair)

Pair already present; no formal addition made. Witness
`finite_to_infinite_witness` applies the headlines
`finite_family_coherent` and `finite_to_infinite_limit` by name at
the Stage 1256 stationary instance. NEGATIVE
`selection_dependence` drops the single named hypothesis of one
fixed selection rule: two good successors with different
projections give two horizon-one equilibria from one start
differing at date one, inhabited concretely by
`selection_dependence_cash_witness` (resting vs one-unit-cash
successor, same selection). `zero_filling_not_uniform` is a second
NEGATIVE (pointwise, not uniform). Qualified `#print axioms`
lines: 16 (supersedes the declaration count above). Governed-family
coherence under backward induction remains OPEN. Label unchanged:
PARTIAL, no upgrade.
