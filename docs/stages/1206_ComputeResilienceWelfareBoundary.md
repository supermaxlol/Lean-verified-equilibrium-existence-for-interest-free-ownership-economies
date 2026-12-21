# Stage 1206: ComputeResilienceWelfareBoundary

**Status: PARTIAL.** Wave 6 assembly and boundary statement. Every
leg cites a Wave 6 stage; welfare rankings hold only under the
stated utility and correlation; the frontier is characterised by
monotonicities and an identity, not enumerated. Wave boundary with
manifest/axiom sync; no publish gate named in PLAN_V2 for 1206
(v2.34@1216).

## What this stage does

A resilience policy (reserve, pool premium, claim-span size,
redundancy) moves three objectives: expected consumption, insolvent
mass (Stage 1192), worst-state shortfall: along a frontier.
Consumption in a state is income minus holding cost, minus premium,
minus the loss the reserve does not cover (`consAt`, `frontier`).
The stage states where ranking policies is legitimate (Jensen /
convex-order comparisons, correlation below one, span expansion),
bundles the wave's acceptance legs and NEGATIVE boundaries, works
Stage 1196's two-state example with a reserve/pool choice, and
proves the payment identity: resilience is bought, not free.

Imports Stages 1197–1205 plus 1196, 1194 and `RiskWelfare`.
Stages 1204 `ComputeSystemViability` and 1205
`PostShockComputeRecovery` were local-only when this stage was
written; they must land in `formal/` before or with 1206, per the
design sequencing (1206 last).

## Results

- `expected_cons_identity`: expected consumption is exactly mean
  income minus holding cost, premium and expected uncovered
  shortfall, for any law.
- `resilience_frontier`: raising the reserve weakly lowers
  insolvent mass and worst-state shortfall and weakly raises
  holding cost. Past full cover, extra reserve at positive holding
  cost strictly lowers expected consumption with insolvent mass
  already zero at both reserves: that frontier segment is pure cost.
- `welfare_ranking_where_valid`: full pooling at the mean weakly
  raises expected utility for concave utility (`RiskWelfare.pooling_gain`);
  pooled variance share is strictly below unpooled variance when
  `ρ < 1` (more than one member, positive variance) and equals it
  at `ρ = 1` (Stages 1198/1202): zero variance return against
  purely common risk. Span expansion weakly raises attainable value
  and can be strict (Stage 1200). No scalar ranking across the
  three frontier objectives is claimed.
- `acceptance_tests_wave6`: nine quantified legs: span criterion
  (1197 `span_characterisation`), voluntary participation at the
  actuarially fair premium (1198 `participation_iff_premium_bound`),
  reserve quantile bracket (1199 `quantile_rule`), span expansion
  (1200 `span_expansion_value`), incidence exhaustion in levels and
  expectation (1201 `incidence_exhausts`), common-mode variance
  floor (1202 `redundancy_bounded_by_correlation`), propagation
  multiplier (1203 `propagation_multiplier`), system viability
  criterion (1204 `system_viable_iff_cumulative`), recovery
  criterion (1205 `capital_recovery_path`).
- `boundaries_wave6`: bundled NEGATIVEs: unspanned wage risk
  (1197), voluntary pooling excludes worst risks at a pooled
  premium (1198), expected-cost optimal reserve leaves positive
  insolvent mass and is not law-solvent (1199), incidence cannot
  fall below the loss (1201), redundancy does not change pooled
  variance share at full correlation (1202), network amplification
  unbounded near the productivity boundary (1203), expected
  viability is not viability and viability is not welfare (1204),
  recovery is not restoration of the original ownership
  distribution (1205).
- `worked_example_resilience`: Stage 1196 numbers: law
  `(2/3, 1/3)`, income `(16, 8)`, mean income `40/3`; loss
  `(0, 3)`, holding cost `1/4`. Reserve `3` is optimal (cost `3/4`
  vs `1` at zero reserve, proved against every reserve level);
  insolvent mass `1/3 → 0`; fair premium for the loss claim is `1`;
  full insurance at that premium raises expected utility
  `u c = -(20 - c)^2` by exactly `21`; frontier points
  `(37/3, 1/3, 3)` at zero reserve and `(151/12, 0, 0)` at
  reserve `3`.
- `regressions`: `ρ = 0` recovers `σ2 / n` independent pooling;
  complete span makes the wage-floor claim tradeable and the Stage
  1194 Borch condition applies; one state collapses the frontier to
  deterministic consumption with zero-one insolvent mass; zero
  reserve and no pool leave income minus uncovered loss.
- `no_free_resilience` (NEGATIVE): payment identity: a policy
  change weakly raising consumption in every state pays, in every
  state, extra holding cost plus extra premium at most the
  shortfall reduction achieved. Unchanged reserve and premium mean
  unchanged consumption; past full cover extra reserve strictly
  lowers consumption everywhere. Aggregate form is Stage 1201
  incidence exhaustion. Simultaneous improvement with no payment
  requires changing the loss or the feasible set: reducing the
  common component or expanding the span, the two genuine free
  parameters.

## Design corrections

- The design's frontier claim "increasing reserve weakly decreases
  expected consumption" is false below full cover (the expected
  shortfall term falls). Replaced by the exact identity plus the
  strict-cost statement past full cover, where it is true.
- Worst-state *consumption* is not monotone in the reserve (covered
  states lose the holding cost); the frontier's third objective is
  worst-state *shortfall*, which is monotone. Recorded in the
  module header.
- The one-state regression is stated as frontier collapse to the
  deterministic case; Stage 1186's economy is not re-cited leg by
  leg, since the frontier objects here are reserve/pool accounting,
  not the 1186 equilibrium structure.

## Supplied vs derived

Supplied: policy space, income and loss processes, law, holding
cost, utility where a ranking is claimed, correlation, span.
Derived: frontier monotonicities, consumption identity, valid
rankings and their vanishing point at `ρ = 1`, acceptance and
boundary bundles, worked example, payment identity.

## Not claimed / retained opens

No scalar welfare ranking of frontier points; no benefit of pooling
or redundancy against purely common risk beyond reserving; general
CRRA stochastic equilibrium existence, capital invariant law
(Stage 1195 module), almost-sure ruin, dynamic reserve control and
endogenous claim supply remain open and are not closed by this
wave. No numbers about any real compute market.

13 declarations (1 structure, 2 definitions, 10 theorems), each with
`#print axioms`. Manifest, lakefile and axiom-log entries follow CI
confirmation at the wave boundary.

## Backfill audit

Witness: `resilience_frontier_witness` applies
`resilience_frontier` by name at `S = Unit`, law `1`, income `10`,
loss `3`, holding cost `1 / 4`, reserve raised from `3` to `4` at
unchanged premium `0`: past full cover, expected consumption
strictly falls and insolvent mass is `0` at both reserves.
NEGATIVE: `resilience_frontier_NEGATIVE` drops the single named
hypothesis `hprem` (premium unchanged) in the same model with the
premium falling to `-10`; expected consumption is `19`, not below
`37 / 4`. Both carry qualified `#print axioms`. Label: PARTIAL,
retained, not upgraded. Not compiled in this backfill round; no CI
verdict in evidence.
