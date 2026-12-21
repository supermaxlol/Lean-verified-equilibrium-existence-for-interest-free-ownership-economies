# Stage 1318: HouseholdOptimalityBinding — household optimality bound to the equilibrium path

**Status: PARTIAL.** Milestone 1 of the closure programme,
second stage. Not compiled in this backfill round; any CI
verdict, manifest, lakefile and axiom-log entries are the
parent's to record. No complete-economy claim is made.

## Objective

Bind labour, consumption, saving, portfolios and the
no-borrowing KKT conditions to the actual equilibrium path
tuple, and pin the saving weights `par.κ` from household
choices. The base had each piece at its own tuple: Stage 1240
best-response correspondences, Stage 1248 hours optimal at the
labour fixed point, Stage 1249 income/expenditure/saving
derived, Stage 1183 KKT conditions, Stage 1255 derived context
and regime at one date, Stage 1256 the equilibrium path whose
dates carry that regime, Stage 1257 share successor at derived
weights. No landed stage stated these as one household plan
read off the path tuple — same state, selection, labour,
compute quantity, distribution, returns and funds at every leg.

## What is proved

- `Binding par s sel`: the per-date package, each field own
  line/type — Stage 1248 `Intra` labour optimality at the
  joined wage on dividend income; chosen hours and stored
  hours each aggregating to `sel.L`; consumption bundle the
  unique Stage 1240 interior best response at unit cost and
  derived expenditure, budget-exhausting with compute spending
  `θ * expenditure`; per-type income non-negative and saving
  at the Stage 1249 marginal rate; no-borrowing KKT at that
  saving (saving non-negative, Euler wedge non-negative,
  complementary slackness, saving zero when `βi * Rg ≤ 1`,
  Euler equality when `1 < βi * Rg`); allocation in the Stage
  1240 portfolio best response at derived returns and funds;
  `ctxOf` fields identified with the derived quantities;
  spending equation `θ * expenditure = γ * output` with both
  sides positive; aggregate saving non-negative.
- `binding_of_regime`: the package holds on the Stage 1254
  domain under the Stage 1255 regime. Labour is Stage 1248
  `hours_optimal` at the regime fixed point; income, rate and
  the constrained/unconstrained dichotomy are Stage 1249
  `savings_nonneg_identity`; wedge and complementary slackness
  are assembled from that dichotomy in Stage 1183 form
  (constrained: wedge `(1 - βi * Rg) / income ≥ 0` at
  hand-to-mouth consumption; unconstrained: Euler equality
  makes the wedge zero; zero income: both zero). Demand is
  the Stage 1240 singleton at unit cost. Portfolio membership
  is the regime clause, identified with context funds.
- `binding_and_field_projections_at_supplied_equilibrium`: at every `t < T` of a Stage
  1256 equilibrium, `Binding` at `(eq.state t, eq.sel t)`,
  price at unit cost, successor shares by `stepK` at `par.κ`,
  and stored hours at `t + 1` aggregating to `eq.sel (t + 1)`
  labour when `t + 1 < T`.
- `kappa_equality_from_supplied_identification`: under the named identification
  `par.κ = OwnershipShareMap.weightsOf par` (Stage 1257) and
  vote agreement, successor shares are Stage 1257
  `shareSuccessor` at patience weights, the Stage 1240 saving
  best response at log curvature and the derived return is
  each type's patience singleton, and `par.κ = par.βi`.
- `canonical_lift_binding`: a Stage 1317 canonical state
  projecting to the date's endogenous state has the same
  capital, ownership and chosen hours, and carries the same
  binding package.
- `binding_witness` (non-vacuity): Stage 1256 stationary
  witness — labour `1 / 4`, compute quantity `1`, output `4`,
  unit goods/compute stocks, positive expenditure, package
  satisfied, hypotheses discharged by `equilibrium_witness`.

## NEGATIVE

- `kappa_not_identified_on_path`: positive weights different
  from patience, and every rescaling of patience, give the
  same saving step at the tuple's shares (Stage 1249
  `saving_weights_not_identified`). `κ` is pinned only up to
  positive scale; `par.κ = par.βi` is a named identification,
  not recovered from the successor.
- `equal_patience_saveStep` (via `saveStep_const_weights`):
  at equal patience the saving step is the identity on simplex
  shares — pinned only up to the initial split.
- `portfolio_unpinned_on_path`: at equalised derived returns
  and positive funds, distinct splits of the tuple's funds are
  both portfolio-optimal (Stage 1240); the allocation is
  optimal, not identified.
- `euler_equality_false_constrained_on_path`: positive derived
  income with `βi * Rg < 1` gives negative desired saving and
  no feasible no-borrowing plan satisfies Euler equality
  (Stage 1183 at the derived income). The KKT inequality
  cannot be strengthened to equality.

## Supplied vs derived

Derived here: the joint package at one tuple, wedge and
complementary slackness from the Stage 1249 dichotomy, the
path reading, the `κ` successor identification under its
named hypotheses, the canonical-state transport, and the four
NEGATIVE statements at the tuple's quantities.

Supplied (not derived here): the Stage 1255 regime at each
date — labour consistency, spending equation, allocation
optimality, supply fill and the rest are regime hypotheses,
discharged along a path only through the Stage 1256 good-set
closure, whose whole-domain form remains open; the
identification `par.κ = weightsOf par` and vote agreement in
`kappa_equality_from_supplied_identification`; stationary expected income in the saving
concept (Stage 1249), so the KKT leg is two-date at derived
income, not full intertemporal plan optimality along the
path; the unit-cost price of the slack regime (Stage 1255),
not formed by household demand. Stored hours are bound only
in aggregate; pointwise equality with chosen hours is not a
regime clause and is not claimed.

## Imports / composes

`CanonicalEconomicState` (1317), `EndogenousFiniteHorizonExistence`
(1256), `OwnershipShareMap` (1257); through them Stage 1255
(`DerivedSelection`, `DerivedRegime`, `computeQty`,
`goodsReturn`, `computeReturnOf`, `outputAt`, `expenditureAt`,
`savingsAt`, `ctxOf`), Stage 1249 (`incomeOf`, `savingOf`,
`marginalSavingRate`, `savings_nonneg_identity`,
`saving_weights_not_identified`), Stage 1248 (`hoursOf`,
`dividendIncome`, `hours_optimal`), Stage 1240
(`householdDemandBR`, `portfolioBR`, `savingBR`,
`householdDemandBR_singleton_continuous`,
`portfolio_split_unpinned_at_equal_returns`), Stage 1183
(`wedge`, `desiredSaving`, `unconstrained_euler_false`).
Nothing is restated; cited results are the originals at the
tuple's quantities. Section-implicit citations carry named
arguments (`householdDemandBR_singleton_continuous`,
`portfolio_split_unpinned_at_equal_returns`,
`regression_stepWith`).

## Limits / open items

- Regime discharge along the whole domain (Stage 1324) and
  successor persistence remain open; binding is conditional
  on the regime the tuple carries.
- Intertemporal household optimality along the path (plan
  optimality against deviations, transversality) is not
  claimed; that is Milestone 3 content (1328).
- Pointwise stored-hours binding and a derived (not named)
  `κ` identification are open; the NEGATIVE results bound
  what identification is possible.
- CRRA demand uniqueness remains open (Stage 1240); the demand
  leg is the log singleton.
- Firm/operator joint optimality and price formation are
  Stages 1319–1320; the joint tuple theorem is Stage 1321.

**Status: PARTIAL.**

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `equilibrium_household_binding_witness` applies the headline at date `0` of the concrete equilibrium. Labour is `1 / 4`.

NEGATIVE. `kappa_not_identified_on_path` shows the successor does not pin the saving weights.

OPEN remainder. The regime at each date and the kappa identification remain supplied.

## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.

## Backfill audit (routine, note only)

Witness/NEGATIVE pair already present, so no formal addition.
Headline applied by name:
`binding_and_field_projections_at_supplied_equilibrium`, in
`equilibrium_household_binding_witness` at date `0`, horizon
`1`, of the concrete equilibrium (labour `1 / 4`). NEGATIVE:
`kappa_not_identified_on_path` — dropping the named
identification `par.κ = weightsOf par`, the successor does not
pin the saving weights beyond positive scale. Count: 12
declarations, each with a qualified `#print axioms`.
Header/note flag: the formal header's Results list names
`binding_witness` but not the later
`equilibrium_household_binding_witness`, and its Status
paragraph still carries a compiled-in-the-library claim; this
note does not repeat that claim and no compilation was run in
this round. The stale name `kappa_pinned` in this note is
corrected above to the formal name. Label remains PARTIAL in
both header and note; no upgrade.
