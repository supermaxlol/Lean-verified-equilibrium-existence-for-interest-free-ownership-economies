# Stage 1204 — ComputeSystemViability

**Status: PARTIAL.** Finite horizon throughout. The kernel is the
cumulative-criterion kernel for a supplied system net-flow path, not an
infinite-horizon kernel computed from a policy class; almost-sure
survival is open and no measure on histories is constructed. Which
policies generate the supplied budgets and paths is not derived.

## Objective

Viability of the whole system — a finite family of project budgets
(operators, pool, household-facing legs, as supplied) plus one shared
reserve, one aggregate capacity path and one clearing condition — in
the three quantifiers of Stage 1192, with project viability and system
viability separated in both directions, a finite viability kernel, and
the Stage 1139 OWRV bridge at system level.

## Construction

The aggregate `sysBudget b R` is itself a Stage 1149 `Budget`, formed
componentwise from the project budgets, with the shared reserve `R`
entering opening cash and opening reserve earmarking exactly once.
`SystemViable` is Stage 1156 `Viable` of the aggregate budget.
`SystemState` carries compute stock, goods stock, reserve and shock
state; `ViabilityKernel f B T` is the set of states at or above the
floor `B` with non-negative goods stock whose reserve covers every
cumulative prefix deficit of the supplied net flow `f` to horizon `T`.

## Results

- `sysBudget_net`, `sysBudget_cash`, `sysBudget_reserve`: aggregation
  is exact; aggregate cash (resp. reserve earmarking) is the shared
  reserve, counted once, plus the sum of project cash paths (resp.
  earmarkings). No double counting of the reserve across projects.
- `system_viable_iff_cumulative` (headline): system viability is
  clearing, the Stage 1156 cumulative capacity-shortfall bound, one
  cumulative cash inequality (opening project cash + shared reserve +
  cumulative aggregate net flow non-negative on every prefix), and
  aggregate reserve integrity.
- `quantifier_chain_system`: pathwise system viability implies law
  solvency, expected solvency and zero insolvent mass for closing
  aggregate cash under any law. Converses fail by Stage 1192's examples
  embedded unchanged.
- `project_vs_system`: (a) a two-project system viable over the
  horizon with one project not viable — aggregate cash absorbs it,
  which is the pool/reserve mechanism of Stages 1198/1199 entering
  through the supplied budgets; (b) every project law-solvent under a
  law concentrated on the good state, yet aggregate cash negative on
  the bad history, with Stage 1203
  `local_viability_not_system_viability` as the propagation form.
  Neither implication between project and system viability holds.
- `kernel_monotone`: kernel shrinks in horizon, grows in reserve and
  in initial stocks.
- `kernel_exit_persistent`, `kernel_empty_persistent`: persistent
  negative system flow exits every state from the kernel at some
  finite horizon; Stage 1156 `finite_reserve_negative_upkeep` on the
  aggregate budget gives the explicit bound. "Kernel empty" is stated
  as no state surviving all horizons, since a large reserve defeats
  emptiness at any fixed horizon.
- `owrv_bridge_system`: constant-parameter case recovers Stage 1139 —
  all-horizon viability forces `δ * B ≤ r` and `q * δ * B ≤ g`, the
  constant replacement path is viable when upkeep is paid, the
  inequalities are OWRV kernel non-emptiness (`sustainable_iff`),
  competitive rent `g = q * (δ + ρ) * B` is sustainable
  (`competitive_sustainable`), and an obsolescence shock below upkeep
  empties the kernel (`obsolete_unsustainable`).
- `viable_financeable_system`: viability equivalent to clearing,
  floor, reserve integrity, the exact subscription inequality on
  aggregate net flow, and aggregate finance-in identically zero when
  every project's is — financeable from receipts plus reserve, no
  external funds hidden in the aggregate. The recognised-receipts leg
  certifying receipts is Stage B2's, cited not restated.
- `expected_viability_not_viability` (NEGATIVE): positive expected
  closing cash, insolvent mass `1 / 2`, law and pathwise failure, and
  kernel exit under persistent negative flow. Mass/finite-horizon
  form only; no almost-sure claim.
- `viability_not_welfare` (NEGATIVE): for every `ε > 0`, a system
  viable over every horizon with consumption identically zero.
  Viability is a constraint set, not an objective; ranking is
  Stage 1206.
- `singleton_recovers`: one project, zero shared reserve, is Stage
  1156 viability exactly.

## Built on

Stage 1156 (`Viable`, `viable_iff_cumulative`, `viable_financeable`,
`finite_reserve_negative_upkeep`, `constant_case_1139`), Stage 1192
(`PathwiseSolvent`, `LawSolvent`, `ExpectedSolvent`, `insolventMass`,
`implication_chain`, `expected_solvent_not_pathwise`,
`law_solvent_not_pathwise`, `budgetOf`), Stage 1139 (`sustainable_iff`,
`competitive_sustainable`, `obsolete_unsustainable`, `projectSys`),
Stage 1203 (`local_viability_not_system_viability`), Stage 1149
(`Budget` accounting). Named arguments are supplied on every
section-implicit citation.

## Supplied vs derived

Supplied: project budgets, shared reserve, aggregate
capacity/investment/outflow paths, clearing condition, floor, shock
law, horizon, net-flow path for the kernel. Derived: aggregate budget
and paths, cumulative criterion, quantifier chain, both separation
directions, kernel monotonicity and exit, constant-case thresholds,
financeability form.

## Design corrections

- Stages 1198/1199 are not imported: pool funding and reserve sizing
  enter through the supplied budgets and shared reserve, and no
  theorem from those modules is used; importing them would leave
  unused imports. The mechanisms are named where the examples use
  them.
- The design's existential policy form of `SystemViable` is realised
  as viability of the aggregate budget for supplied paths; a policy
  class generating the paths is not formalised, and the status line
  says so.
- "Kernel empty iff persistent negative upkeep" is stated in the
  correct quantifier form (every state exits at some finite horizon),
  since at fixed horizon a sufficiently large reserve always survives.
- Stage 1195 is not cited; no stationary law for capital is used.

## Not claimed

Infinite-horizon or almost-sure system viability (OWRV
`InfiniteSurvival` is the external benchmark, not imported as a
claim), stationary distribution for system stocks, welfare ranking of
viable systems (Stage 1206), recovery dynamics (Stage 1205), any
real-economy number.

## Backfill audit

22 audited declarations, each with `#print axioms`. Witness:
`kernel_exit_persistent_witness` applies `kernel_exit_persistent` by
name at persistent negative flow `s = 1`, floor `B = 0`, state
`Kc = 0`, `K = 0`, `reserve = 1` over `Fin 2`: the state exits the
kernel at some finite horizon. NEGATIVE:
`kernel_exit_persistent_NEGATIVE` drops the single named hypothesis
`hs` (`0 < s`) in the same model; at `s = 0` the same state is in the
kernel at every horizon, so no exit horizon exists. Both carry
qualified `#print axioms`. Label: PARTIAL, retained, not upgraded.
Not compiled in this backfill round; no CI verdict in evidence.
