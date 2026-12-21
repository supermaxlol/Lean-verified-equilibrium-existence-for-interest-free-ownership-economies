# Stage 1246: ComputeEquilibriumViability: equilibrium intersected with viability


**Status: PARTIAL.** Characterisation of viability for a supplied equilibrium path. Existence is OPEN until Stage 1244 is repaired. The worked example has trivial clearing and is not an equilibrium witness. Finite horizon, fixed constitution and access within the horizon, supplied floor, reserve, shock and cost paths, constant-case OWRV only. Integrated in v2.31 and compiled in the library. Manifest, lakefile and axiom-log entries are in the integrated library. No complete-economy claim is made.

## What is proved

Equilibrium (Stage 1244), viability (Stages 1156/1204) and
recovery (Stage 1205) exist separately in the base, with no
joins between them: Stage 1244's own NEGATIVE records that
clearing at every date does not imply surviving, and Stage
1205's recovery path has no link back to `Viable` at all.
This stage proves the three joins.

- `viabilitySlack`: cash slack at a date: the smaller of
  opening cash plus cumulative net flow and that cash less
  the reserve earmarking, the two cumulative quantities Stage
  1156's criterion binds.
- `ViableEquilibrium`: a Stage 1244 equilibrium, an
  investment path realising its compute-stock transitions at
  the total outflow rate, and Stage 1156 viability at its own
  budget, stock path and clearing predicate. Data plus proof,
  no new economy bundle.
- `equilibrium_paths`: the investment path and budget/book
  persistence are extracted from an equilibrium's steps, not
  supplied.
- `viable_iff_cumulative_of_supplied_equilibrium` (headline join):
  an equilibrium is viable to horizon `T` exactly when the
  cumulative shortfall, cumulative cash and reserve-integrity
  conditions hold along its path (Stage 1156
  `viable_iff_cumulative`, clearing leg discharged by the
  equilibrium's own selections), with the financeable form
  (Stage 1156 `viable_financeable`), kernel membership of
  every feasible state on the path above the floor (Stage
  1238 `kernel_inside_feasible`), receipts equal to the
  book's settled receipts at every feasible state, and the
  first failure date named when viability fails (Stage 1156
  `failure_date`).
- `governanceBudget` and
  `governance_decision_preserves_viability` (headline join):
  booking a non-negative dated governance cost path on the
  maintenance line preserves viability exactly when
  cumulative cost fits inside `viabilitySlack` at every date
  to the horizon. The decision is priced by cited incidence
  legs, none re-derived: amendment cost incidence and the
  maintenance-line budget form (Stage 1230), controller fee
  incidence (Stage 1232), appeal financing (Stage 1234), the
  deterrence budget an amendment moves (Stage 1220), and the
  budget telescope the cost line enters (Stage 1243).
  Decision, then budget line, then kernel.
- `recovery_reenters_kernel` (headline join): Stage 1205's
  capital recovery path reaches any floor below the invariant
  band's lower edge by an explicit first date, and at that
  date the system state lies in Stage 1204's viability kernel
  under the stated reserve condition. Cited alongside:
  `recoveryTime_spec`, the refill trade-off priced inside the
  budget identity (`reserve_refill_tradeoff`, restated with
  earmarking less draws on the right-hand side), ownership
  drift during recovery (`ownership_drift_despite_assumed_capital_convergence`),
  `recovery_not_restoration` retained: capital viability is
  restored, the distribution is not: and
  `repeated_shocks_no_recovery`.
- `owrv_constant_regression`: constant-case viability recovers
  Stage 1139 `sustainable_iff` through Stage 1156
  `constant_case_1139` and Stage 1204 `owrv_bridge_system`;
  the obsolescence shock empties the kernel (Stage 1139
  `obsolete_unsustainable`); a singleton system with no shared
  reserve is Stage 1156 exactly (Stage 1204
  `singleton_recovers`). Constant case only; no stochastic
  OWRV claim.
- `worked_example_viable_equilibrium`: the Stage 1186 numbers
  continued: goods capital `8`, compute capital `4`,
  consumption `8`, saving plus retained `6`. At stationary
  stock `4`, outflow rate `1/2`, replacement `2`, unit net
  receipts and opening cash `3`: viable at floor `2` over
  every horizon, slack `3 + t` computed by unfolding (slack
  `3` at date `0`, `5` at date `2`), a governance act costing
  `1/2` per date preserved by the headline iff, and after a
  shock halving the stock to `2` the recovery path
  `4 - 2 * (1/2)^t` (values `2, 3, 7/2`) re-enters the kernel
  at floor `7/2` first at date `2`.
- `boundaries_wave10` (NEGATIVE) and `viability_not_stability`
  (NEGATIVE): below.

## Acceptance table (Wave 10)

`acceptance_tests_wave10` bundles quantified headline legs,
cited not re-derived. Supplied means the hypothesis is named
in the leg; derived means the cited stage proved it.

| Stage | Leg | Supplied | Derived |
|---|---|---|---|
| 1237 | `state_projection_1024` | selections, positivity, hours, factor prices, issuance, simplex | Stage 1024 finite-economy projection |
| 1237 | `stationary_state_embedding` | budget, constitution, access, book, share stationarity | stationary equilibria embed as constant dynamic states |
| 1238 | `feasible_nonempty_compact_convex` | truncation bounds, price floor | truncated projection nonempty, compact, convex; outflow rate in `(0,1)` |
| 1238 | `feasible_invariant` | feasible state, step, investment bounds, governance ranges | successor feasible |
| 1239 | `dispatchBR_properties` | capacities, feasible dispatch exists | dispatch BR nonempty, convex, closed graph, compact feasible set |
| 1239 | `supplyBR_properties` | capacities | supply BR nonempty, convex, closed graph, tied segment |
| 1239 | `firmDemandBR_singleton_continuous` | parameter positivity, price floor | singleton demand, continuity, expenditure share |
| 1240 | `householdDemandBR_singleton_continuous` | taste interior, price floor | singleton demand, budget exhaustion, continuity |
| 1240 | `portfolioBR_interval` | funds non-negative | corner/interval portfolio BR, nonempty, convex |
| 1241 | `fixed_rule_esc_determinate` | rule agreement, audit/attestation bounds | audit budget iff, joint-error floor, cap agreement |
| 1241 | `governanceBR_finite_closed` | weights non-negative | governance BR finite, nonempty iff, closed |
| 1242 | `excessDemand_nonempty_convex_closed` | parameter/state/context positivity | excess demand nonempty, convex, closed graph in price |
| 1242 | `clearing_identification` | unit-cost price, funding signs, dispatch merit order | clearing selection iff integrated clearing bundle |
| 1243 | `walras_inequality` | positivity, price box, budget consistency | Walras value non-positive |
| 1244 | `finite_horizon_equilibrium_of_unsatisfiable_consistency` | feasible start, date consistency, terminal condition | finite-horizon equilibrium exists |
| 1244 | `stationary_regression` | feasible stationary state, clearing selection | constant equilibrium at every horizon; stationary aggregates pinned |
| 1245 | `fibre_characterisation` | observables map | identified set is the exact fibre |
| 1245 | `aggregates_unique_splits_free` | stationary equations, positivity | aggregates unique |
| 1245 | `state_price_identified_set` | traded claims, reference state prices | identified set is the affine fibre |

## Boundaries (NEGATIVE)

`boundaries_wave10`: state is not equilibrium and a supplied
issuance rate is not a voted one (1237); feasible is not
viable and invariant is not attracting (1238); supply is not
a function, no continuous supply selection, and firm demand
has no zero-price extension (1239); household demand is
empty at full taste and unbounded near zero price (1240); no
fake convexity in rule space and governance is not
continuous in weights (1241); the clearing map is not a
function and boundary prices do not clear (1242); Walras is
not clearing and par accounting breaks it by exactly the gap
(1243); existence is not uniqueness and not viability
(1244); multiplicity is not identification failure and
identification is not existence (1245).

`viability_not_stability`: the Stage 1185 two-cycle at
outflow rate `1/2` around stock `4` from `2` is viable at
floor `2` over every horizon and does not converge; viable
systems exist with consumption below any positive bound
(Stage 1204 `viability_not_welfare`), with the Stage 1206
resilience frontier and no-free-resilience legs alongside.
Viability is survival, not stability and not welfare.

## Supplied versus derived

Supplied: the floor `B`, the shared reserve where the system
form is used, the horizon, the terminal condition form, the
shock and policy paths in recovery, the governance cost path,
and every hypothesis Stage 1244 already names. Derived: the
equilibrium∩kernel criterion in cumulative and financeable
form, the preservation iff against `viabilitySlack`, the
kernel re-entry date, and the constant-case regressions.

## Deviations from the design sketch, recorded

- The kernel is not folded into `ViableEquilibrium`: Stage
  1204's `ViabilityKernel` is a set of system states for a
  supplied net-flow path, its shock-state field unused and
  the stocks static bounds, so it does not know the Stage
  1237 state type. Viability is stated through Stage 1156's
  `Viable` at the equilibrium's own budget, stock path and
  clearing predicate; kernel membership is proved where it
  honestly applies (feasible states above the floor, recovery
  re-entry). Consequently `ViableEquilibrium` takes the floor
  `B` only; the shared reserve `R` appears in the system-form
  legs (`owrv_constant_regression`, recovery kernel state).
- `viabilitySlack` is a function of a budget and a date, not
  of parameters and an equilibrium: the slack is a budget
  quantity, and the governance theorem is stated at that
  generality.
- The recovery re-entry date is the explicit first hitting
  date of the floor (`Nat.find`), with Stage 1205
  `recoveryTime_spec` cited as a leg; the two dates answer
  different questions (floor crossing versus band proximity).
- Acceptance and boundary legs are headline components of
  the cited theorems, quantified in full, not whole
  conjunctions restated.
- The worked-example recovery path is the explicit formula
  `4 - 2 * (1/2)^t` computed by unfolding, not an
  instantiation of Stage 1205 `pathKc`.

## Not claimed

A complete economy, general equilibrium existence,
uniqueness, stability, welfare optimality, or any number
about a real economy. Retained opens: endogenous amendment
within the horizon, infinite horizon, an invariant law for
compute capital, ergodicity derivation, LP duality under
binding shared inputs, identity uniqueness in the world,
metering truth, almost-sure ruin, and every hypothesis Stage
1244 names.

Witness status: OPEN. A witness waits for Stage 1244 repair or the renamed characterisation form in Batch F. No True-clearing witness is claimed.

## Batch F hollow audit

PARTIAL characterisation of a supplied equilibrium path. No equilibrium existence is proved. Worked example is not an equilibrium witness. Witness is OPEN until a real equilibrium instance exists.

## Backfill witness and NEGATIVE

Witness and NEGATIVE added.
`governance_decision_preserves_viability_witness` applies the
governance headline by name at the worked-example budget with
cost `1 / 2` per date to horizon `2`. It is a witness for that
headline only, not an equilibrium witness: equilibrium existence
and the equilibrium witness remain OPEN, exactly as recorded
above. `governance_cost_nonneg_necessary_NEGATIVE` drops the
single named hypothesis `hc : ∀ t, 0 ≤ c t` in the same budget
family: receipts `-1`, opening cash `3`, negative cost `-1`
rescues a budget that is not viable to horizon `4`, so the
preservation iff fails without `hc`. Corrected count: fourteen
declarations (three definitions, eleven theorems). Status
remains PARTIAL; no label upgrade. Not compiled in this round;
CI is the verdict.
