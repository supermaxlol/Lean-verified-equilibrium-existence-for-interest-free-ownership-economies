# Stage 1335: StochasticHouseholdFirmOptimality

**Status: PARTIAL.** Integrated in v2.32, compiled in the library; CI compiles the integrated library. Manifest, lakefile and axiom-log entries follow CI
confirmation.

Milestone 4, target 1335. The base has the pieces in separate
packages: Stage 1190 state-contingent firm replacement policy,
Stage 1193 worker-owner join pathwise under shocks, Stage 1278
clearing state prices from CRRA choices over state-contingent
budgets, Stage 1279 stochastic context derived state by state
from Stage 1255 choices. This stage joins them in one supplied
package and settles the exact form of the price identification
Stage 1279 left open.

## Built on

Stage 1278 (`Economy`, `Valid`, `demandOf`,
`aggregateExcessDemand`, `walras_inequality`,
`stochastic_crra_equilibrium_exists`, `complementary_slackness`,
`existence_not_uniqueness`, `zero_price_no_extension`,
`witnessEconomy`, `crra_witness`); Stage 1279
(`StochasticDerivedSelection`, `ctxOfStochastic`,
`PathwiseConsistent`, `stochastic_consistency`,
`stochastic_derived_clearing`,
`expected_context_not_pathwise_context`,
`stochastic_context_witness`); Stage 1255 (`DerivedRegime`,
`hucost`, unit-cost clearing); Stage 1190 (`Policy`, `pathKc`,
`grossReturnC`, `policy_admissible`, `band_invariant_compute`,
`replacement_policy_trichotomy`,
`no_statewise_return_equalisation`); Stage 1193 (`StochGE`,
`outPath`, `clearing_every_history`,
`incomes_exhaust_every_history`); Stage 257 `MaximumTheorem`
(`val`, `budget`, `demand`, `simplex`, `demand_subset`).

## Results

- `HouseholdOptimal`, `excessOf`, `JointHouseholdClearing`:
  household optimality as explicit plans over state-contingent
  budgets, aggregate excess, optimality plus statewise clearing.
- `household_optimal_budget`, `household_optimal_utility_max`:
  optimal plans lie in the capped budget, respect the budget
  inequality, and maximise utility over that budget.
- `aggregate_budget_of_household_optimal`,
  `walras_of_household_optimal`: summed budget inequality and
  nonpositive Walras value, derived from optimality.
- `household_clearing_exists`: clearing state prices and an
  explicit optimal plan family clearing statewise, with the
  Stage 1278 floor regime split retained.
- `clearing_complementary_slackness`: at exact Walras value,
  price times excess vanishes in every state.
- `FirmPolicyBounds`, `firm_policy_admissible`,
  `firm_policy_band`, `firm_policy_trichotomy`: Markov firm
  policy admissible (future-peeking rules are not), compute stock
  in its invariant band on every history, replacement
  trichotomy with mean-rule shortfall quantified.
- `worker_owner_pathwise`: factor exhaustion and compute
  clearing on every history, joined with income exhaustion and
  goods clearing.
- `IdentifiedUpToScale`, `identified_iff_constant`,
  `simplex_identified_scale`, `constant_simplex_price`:
  identification of state prices with a scalar price up to scale
  holds iff the state price is constant across states and
  positive somewhere; on the simplex it forces the uniform price
  `1 / card S` with scale `1 / (card S * u)`.
- `JointPackage`, `joint_stochastic_optimality` (headline): one
  supplied package through all legs — optimal clearing household
  plans at derived state prices, derived context consistent and
  clearing at unit cost in every state, firm stock in band with
  trichotomy on every history, Walras inequality, and the
  conditional identification conclusion.

## Supplied vs derived

Supplied, in `JointPackage`, field by field: Stage 1278 economy
and validity; canonical parameters and validity; governance
menu; domain bounds; per-state derived selection with per-state
domain membership (successor adequacy in every reachable state)
and per-state Stage 1255 regimes; technology shock process; firm
replacement policy and its band bounds. The coupling between the
Stage 1278 economy and the derived context is only the shared
state and type index sets. Derived: everything in Results.

## Open gap (why PARTIAL)

1. Coupling: endowments, budgets and funds are not derived from
   the canonical derived context, so household optimality is not
   yet optimality at canonical incomes.
2. Price identification: the exact condition is characterised
   (constancy across states; scale forced by the simplex), but
   constancy of clearing state prices is not derived from
   choices. A genuinely state-contingent clearing price is not
   identified with unit cost.
3. Firm optimality: the policy is supplied with band bounds;
   feasibility, admissibility and trichotomy are derived, but
   the policy is not derived as a firm best response to the
   clearing state prices.

## NEGATIVE

- `negative_no_literal_unit_cost_identification`: with at least
  two states, no simplex state price equals `1` in every state;
  literal identification with unit cost is false, not merely
  unproved. Identification is up to scale and only under
  constancy.
- `negative_no_statewise_joint_optimum`: flipped compute return
  ranking across two states — no single allocation optimal in
  both (Stage 1190). Joint optimality across states survives
  only in expectation.
- `negative_splits_not_pinned`: optimal clearing type splits
  free, aggregates pinned (Stage 1278).
- `negative_expected_not_pathwise`: expected consistency does
  not upgrade to pathwise (Stage 1279).
- `negative_zero_price_no_extension`: demand blows up at zero
  price; interior best response empty at full taste (Stage
  1278). Floor and taste interiority are essential.

## Non-vacuity witness

`joint_witness`: Stage 1278 witness economy and Stage 1279
witness context joined with an explicit two-state technology
process (outflow rate `1 / 4` per state) and constant replacement
policy `π s Kc = 1` in band `[4, 4]` form a `JointPackage`; the
headline applies. Uniform price on two states is identified up
to scale with unit cost `1` at scale `1 / 2`, equals
`1 / card (Fin 2)`, and literal identification fails there.

## Not claimed

Separate household and firm optima are jointly optimal
statewise; clearing state prices are constant, equal unit cost,
or unique; household plans are unique; welfare optimality; any
number about a real economy.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `joint_witness` already applies `joint_stochastic_optimality` at the two state witness.

NEGATIVE. Five named negatives cover unit cost identification, statewise optima, splits, expectation, and zero price.

OPEN remainder. The joint package and its identification constants remain supplied.

Backfill recheck (2026-12-21): no `Witness1335` module; the pair is
already in `formal/StochasticHouseholdFirmOptimality.lean`
(884 lines, 26 declarations, 26 qualified `#print axioms`).
`joint_witness` applies `joint_stochastic_optimality` by name to the
explicit `JointPackage (Fin 2) (Fin 1) (Fin 1) (Fin 1) Unit`
(outflow `1 / 4`, constant policy `1`, band bounds `1`, `1 / 4`);
principal NEGATIVE `negative_no_literal_unit_cost_identification`
drops constancy at the unit value — a simplex price on at least two
states is not `1` in every state, identification is up to scale only
(uniform `1 / 2` at scale `1 / 2` in the witness). Five NEGATIVEs in
total, as listed above. Label remains PARTIAL, not upgraded. This
recheck was note-only and not compiled locally; no compile verdict
is claimed for this round.
