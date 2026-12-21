# Stage 1396: Macroeconomic viability and resilience

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 16
(1392–1396), Stage 1396, milestone capstone: long-run
viability, crisis absorption, recovery, sustainable
reproduction. Landed base: productive technology serves
non-negative demand and reproduces at that stock
(`SelfReproduction.leontief_solution`,
`reproduction_path`, Stages 872–877), one-good steady
stock and failure boundary (`one_good_stock`,
`no_reproduction_one_good`); demand fall keeps output
non-negative and never rising, unproductive technology
serves no demand (`NetworkResilience`, Stage 1078) —
grep-verified in `formal/`. `ViabilityForever` (1275)
prose-cited only. stage integrated in v2.32 only; integrated in v2.32,
Neighbours 1392–1395
prose-cited only, not imported.

## Model

One economy, one capital stock. Next capital =
(1 − depreciation) · capital + investment; replacement
need = depreciation · capital; reproduction gap =
max (need − investment) 0. Surplus = output −
consumption − upkeep. Buffer = reserve + surplus;
unabsorbed shock = max (shock − buffer) 0. Recovery
scales gap by (1 − rate) per period. `ResilienceSystem`
also carries second shock, target capital, two sector
outputs, two capacities, demand, minimum capital, fixed
upkeep, output coefficient, replenishment.
`ViableAt`: capital ≥ minimum ∧ reserve ≥ 0.

## Results

- `capital_reproduction_threshold`: next − stock =
  investment − need; next ≥ stock iff investment ≥
  need, equal iff equality, below by exactly the gap
  when short; gap zero/positive thresholds.
- `sustainable_reproduction_budget`: consumption +
  upkeep + need ≤ output iff need ≤ surplus; allocation
  identity; investment within surplus leaves
  non-negative residual — no outside inflow needed.
- `crisis_absorption`: unabsorbed zero iff shock ≤
  buffer, positive iff not; reserve after ≥ 0 iff
  shock ≤ reserve; reserve + surplus absorbs up to
  their sum; antitone in buffer.
- `recovery_dynamics`: gap scales by (1 − rate), two
  periods by its square; rate in (0,1) ⇒ positive gap
  strictly shrinks, stays positive; capital toward
  target: distance scales, strictly rises below target.
- `steady_state_convergence`: steady capital
  investment/depreciation reproduces itself; deviation
  scales by (1 − depreciation); below steady, next
  capital strictly between stock and steady level.
- `diversification`: two-sector average between min and
  max sector output; one-sector shock moves average by
  exactly half the shock < concentrated loss.
- `redundancy`: each capacity ≥ demand at
  non-negative demand ⇒ either failure survivable; total exactly demand with both
  positive ⇒ neither alone meets demand.
- `viability_invariance`: viable state stays viable
  under replacement investment and feasible draw;
  shock keeps capital ≥ minimum iff within capital
  margin.
- `hysteresis_threshold`: net surplus = (coefficient −
  depreciation) · capital − fixed upkeep; positive iff
  capital > fixed/(coefficient − depreciation);
  monotone in capital.
- `reserve_rebuilding`: two replenishment flows
  restore stock iff shock ≤ twice flow, three iff
  ≤ three times; half shock per period exact.
- `resilience_margin`: margin = min reserve surplus;
  shock within margin iff within both; margin positive
  iff both positive; within-margin shock absorbed
  at non-negative surplus.
- `macroeconomic_viability_and_resilience` (headline,
  Milestone 16 capstone): reproduction, budget funding,
  absorption, recovery shrinkage, steady state,
  diversification halving, viability invariance, margin
  absorption in one statement.

## NEGATIVE

- `hysteresis_NEGATIVE`: coefficient 1/2, fixed 30,
  depreciation 1/10, threshold capital 75; capital 100
  net surplus 10, capital 60 net surplus −6, identical
  parameters. Below threshold reproduction sign flips.
- `repeated_shocks_NEGATIVE`: reserve 90 absorbs shock
  50 (leaves 40), second shock 60 short by 20, pair
  exceeds reserve by 20; general form included.
- `zero_margin_viability_NEGATIVE`: capital = minimum
  150, reserve 0, investment = replacement 15 reproduces
  today, yet every positive shock drives reserve
  negative and capital below minimum. Viability without
  margin is survival with no resilience.

## Witness (concrete)

Capital 200, depreciation 1/10, need 20, investment 25,
next 205, gap 0. Output 300, consumption 180, upkeep
40, surplus 80, budget 240 ≤ 300. Reserve 90, shock 50,
after 40, buffer 170, unabsorbed 0, margin 80.
Replenishment 25 twice restores 90. Recovery 1/4 toward
target 240 reaches 210, distance 30; recovery gap 40 →
30. Steady capital 250. Sectors 120/80 average 100.
Capacities 210/210 vs demand 200. Minimum 150, capital
margin 50. Coefficient 1/2, fixed 30, net surplus 50.
Viable. 20 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Capital, depreciation, investment | Next capital, need, gap, steady capital |
| Output, consumption, upkeep | Surplus, reproduction budget |
| Reserve, shocks, replenishment | Buffer, unabsorbed, rebuilding |
| Recovery rate, target | Gap scaling, distance scaling |
| Sectors, capacities, demand | Diversified output, redundancy |
| Minimum, fixed upkeep, coefficient | Viability, hysteresis threshold, margin |

## Built on / not claimed / honest gaps

Built on `SelfReproduction` (872–877),
`NetworkResilience` (1078), cited as proved there;
`ViabilityForever` (1275) prose-cited. Not claimed /
gaps: thresholds are accounting boundaries at supplied
parameters, not measured resilience; recovery at
supplied rate is a path shape, not a forecast; viability
is capital/reserve arithmetic, not welfare or ecological
sustainability; stochastic shocks; endogenous
investment/saving/recovery; sectoral reallocation;
price/wage adjustment in recovery; ecological stocks
(Milestone 17); open-economy shocks (Milestone 18);
join of margin criterion to 1275 all-horizons kernel;
join to landed GE; no real numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain on this host, so no compile claim — first
full check is integration build + axiom harvest. Main
risks: `norm_num` unfolding witness projections,
min/max and `ViableAt`; tuple indices in headline;
`linear_combination` steady-state identities;
`le_min_iff`/`lt_min` names; named-argument citations
(`SelfReproduction.leontief_solution` implicit A/c,
`NetworkResilience.demand_drop_bounded` implicit
A/c/c'/x/x', qualified `mulVec`/`vecMul`/`Productive`
restatements); import weight of `NetworkResilience`
(pulls `ProductiveNetwork`, `SupplyChainRisk`);
`noncomputable section` placement.
Audit: 1018 lines, 35 declarations, 35 qualified
`#print axioms`, fields one per line, clean token
audit (no sorry/admit, no lambda, no tool mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
Composition OPEN: `cited_resilience_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

Backfill check (2026-12-21): witness/NEGATIVE pair already present
in formal — `headline_witness` applies the headline theorem by
name at `witnessSystem`, with `hysteresis_NEGATIVE`, `repeated_shocks_NEGATIVE`, `zero_margin_viability_NEGATIVE` (3 NEGATIVEs).
No formal edit made in this round. Label PARTIAL aligns formal
and note; not upgraded. Not compiled locally in this round;
no compile claim — CI/lane verdict remains the check.
