# Stage 1193: Stochastic worker-owner GE, partial depreciation

Module: `formal/StochasticWorkerOwnerGEPartialDepreciation.lean`
Namespace: `StochasticWorkerOwnerGEPartialDepreciation`
Status: **PARTIAL**

Wave 5 (stochastic ownership economy, milestone C), core stage. Stages
1187–1192 made demand, technology, the joint shock law, the replacement
policy, dispatch and solvency state-contingent. This stage joins owners
and workers in one economy under those shocks, with partial depreciation
`δ, δc ∈ (0, 1)` and compute as a productive input, extending Stage 1132
(full depreciation, no compute, workers consume wages; partial
depreciation with workers under shocks was named open there) and Stage
1180 (deterministic worker saving). Restricted form per wave discipline:
log utility for pathwise optimality, CRRA only through saving-share and
precautionary signs. Quantifiers are labelled pathwise / in expectation
/ stationary-law and never conflated; no measure on histories is
constructed and "almost surely" is not used. **The wage-risk NEGATIVE
is retained in full: ownership does not insure wage risk.**

**Supplied:** kernel, state-contingent productivity, outflow rates and
expenditure (inside the Stage 1188 `TechShock` and Stage 1187
`DemandShock`), parameters, initial capital and the Stage 1130
household population, history-indexed capital/compute/labour paths
(constructed from the policy rules of Stages 1123, 1177, 1179, 1180),
leg-specific plans, prices and bounds. Nothing about the shock law is
derived. **Derived:** statewise factor exhaustion with the compute
bill, owner optimality pathwise and in expectation, worker Euler forms,
saving feedback and threshold, the state-contingent saving share and
its regressions, the precautionary sign, state-contingent labour, the
retained NEGATIVE.

## Results

- `StochGE`, `outPath`: the economy object: `TechShock` + `DemandShock`
  on one finite state space, parameters, `Households ι K0` extended not
  replaced (no competing household definition), paths by history;
  output is Stage 1167 `Y` at the realised state.
- `clearing_every_history` (pathwise): rent, wage and compute payments
  exhaust output in shares `α`, `1 - α - γ`, `γ` at every date of every
  history (Stage 1167 `factor_shares` at the realised state), compute
  bill `γ * Y` state by state, household compute demand clears in every
  state (Stage 1187 `clearing_statewise`). Mean-demand clearing is not
  claimed.
- `incomes_exhaust_every_history` (pathwise, regression leg): Stage
  1132 capital clearing, income exhaustion and goods clearing at
  productivity `A (h t)`: the `δ = 1`, no-compute leg retained exactly.
- `owner_optimal_pathwise` (pathwise, then in expectation): Stage 1123
  `owner_pathwise_optimal` at partial depreciation, `expected_gain`
  under any supplied probability over histories, and Stage 1177
  `euler_partial` for the compute-augmented return leg. Dividends share
  return risk proportionally; they are not phrased as insurance.
- `worker_euler_statewise` (pathwise): Stage 1132 `boundary` equality
  state by state for interior workers; constrained workers hand-to-mouth
  optimal in KKT inequality form (Stage 1183
  `constrained_worker_hand_to_mouth`); unconstrained Euler false where
  the constraint binds (`unconstrained_euler_false`, retained).
- `worker_saving_feedback_stochastic` (pathwise): Stage 1180
  `accumulation_threshold` trichotomy, `saving_feedback` funding identity
  with worker saving inside it and next date's capital read off it along
  the history, `hand_to_mouth_optimal_path` below the threshold.
- `saving_share_state_contingent` (pathwise): Stage 1123 `saving_share`
  at the realised state: `α * β - (1 - β) * (1 - δ) * K / Y`, not the
  constant `α * β`: plus `resources`, and `δ = 1` recovering `α * β`
  exactly (regression to Stage 1132).
- `precautionary_leg` (in expectation, saving-share comparison only):
  curvature `σ > 1` return risk raises the optimal saving share (Stage
  1190 `precautionary_replacement`, i.e. Stage 1111 `precautionary`;
  curvature written `σ`, `γ` being the compute exponent); log utility
  saving split is return-law independent (Stage 1111 `log_neutral`).
  Not CRRA equilibrium existence.
- `labour_state_contingent` (pathwise): larger shares, larger dividends,
  weakly fewer hours (Stage 1179 `dividend_income_effect`); idle-corner
  states characterised exactly (`idle_corner_path`).
- `degenerate_and_independent_regression`: constant productivity and
  history-independent paths collapse output to the deterministic Stage
  1167 form (the stochastic layer contains the Wave 4 economy);
  independent joint law recovers zero covariance and factorising means
  (Stage 1189 `independence_recovers`).
- `ownership_does_not_insure_wage_risk` (NEGATIVE, headline, retained):
  a labour-only household consumes its wage and two histories agreeing
  before `t`, differing in the shock at `t`, give different consumption
  (Stage 1132 `wage_risk` inside the partial-depreciation compute
  economy); below the accumulation threshold it cannot self-insure by
  saving either: consumption moves one-for-one with the wage state
  (Stage 1180 `ownership_not_insurance`). Ownership shares return risk
  proportionally; it does not share wage risk. Insurance requires Stage
  1194's state-contingent instruments, not shares alone.

- `taste_above_one_no_household_demand_NEGATIVE` (NEGATIVE): dropping
  `θ < 1` makes goods demand negative. The household clearing leg
  fails in the same `StochGE` economy.
- `witnessStochGE`, `headline_witness` (backfill witness, not
  compiled in this round, no CI verdict in evidence): the headline
  `ownership_does_not_insure_wage_risk` applied by name at two shock
  states (productivity `1`, `2`), uniform kernels,
  `α = β = δ = 1 / 2`, `γ = δc = 1 / 4`, `K0 = 1`, households
  `ℓ = ![1, 0]`, `k0 = ![0, 1]`, unit paths, histories constant `0`
  and constant `1`, household `0`, date `0`, `w = 0`, `Hh = 1`.
- `hdiff_drop_NEGATIVE` (backfill NEGATIVE, not compiled in this
  round, no CI verdict in evidence): same economy, dropping the
  named hypothesis `hdiff` (productivity differs at date `t`) by
  taking both histories constant `0`; the consumption-difference
  leg fails. Third NEGATIVE in the module, after the headline
  wage-risk NEGATIVE and
  `taste_above_one_no_household_demand_NEGATIVE`. Label remains
  **PARTIAL**, aligned with the formal header; manifest/axiom-log
  counts follow CI confirmation.

## Built on

Stage 1132 (`boundary`, `capital_clears`, `goods_clear`,
`incomes_exhaust`, `wage_risk`), Stage 1123 (`owner_pathwise_optimal`,
`expected_gain`, `saving_share`, `resources`), Stage 1180
(`saving_feedback`, `accumulation_threshold`,
`hand_to_mouth_optimal_path`, `ownership_not_insurance`), Stage 1183
(`constrained_worker_hand_to_mouth`, `unconstrained_euler_false`),
Stage 1177 (`grossReturn`, `euler_partial`), Stage 1179
(`dividend_income_effect`, `idle_corner_path`), Stage 1111
(`precautionary` via Stage 1190, `log_neutral`), Stages 1187–1190
(`DemandShock`, `clearing_statewise`, `TechShock`,
`independence_recovers`, `precautionary_replacement`), Stage 1167 (`Y`,
`rentC`, `wageC`, `rC`, `factor_shares`), Stage 1130 (`Households`),
Stage 1040 (kernel language inside `tech`/`demand`). All citations with
section-implicit parameters supply named arguments; every cited name
and signature was verified by grep against `formal/`.

## Status and limits

PARTIAL, restricted form as designed: log-utility pathwise core, CRRA
only as a saving-sign leg, paths constructed from policy rules rather
than a general fixed-point existence theorem: Stage 1046's open item
(dynamic production existence in general) stays open and is named.
Finite shock states only; no measure on histories; no stationary law
for capital (Stage 1195); no risk-sharing instruments (Stage 1194).
Design note: the design's `StochGE` sketch listed kernel/productivity
fields separately; implementation carries the integrated Stage 1188
`TechShock` and Stage 1187 `DemandShock` structures instead, so the
kernel language is inherited, not redefined. The worker-saving leg
along a history is stated at a supplied constant productivity `A₀` for
the Stage 1180 wage/return paths, as that stage's interface requires;
the state-contingent wage bill itself is in
`clearing_every_history`. No claim about a real economy.
