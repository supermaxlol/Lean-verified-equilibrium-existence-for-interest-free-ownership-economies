# Stage 1189: Correlated compute shock law

Module: `formal/CorrelatedComputeShockLaw.lean`
Namespace: `CorrelatedComputeShockLaw`
Status: **PARTIAL**

Third stage of Wave 5 (stochastic ownership economy, milestone C).
Stages 1187/1188 put compute demand and compute technology under
separate finite-state Markov processes; this stage joins them with a
supplied joint kernel on the product state space `S × T`, so demand
can be high exactly when capacity is impaired. Correlation is an
assumption about the world, listed as supplied; nothing about the
joint law is derived except stationary laws and means from Stages
1047/1110. Three quantifiers are kept separate throughout, per wave
discipline: pathwise, in expectation, stationary-law. No
almost-sure claim anywhere. No new kernel, expectation or
admissibility definition (Stage 1040 language only). Imports
`ComputeDemandMarkovProcess` (1187) and
`ComputeTechnologyMarkovShocks` (1188) by name; their declarations
(`DemandShock`, `spend`, `TechShock`, `δcS`) were verified from the
integrated files (both modules are now in `formal/`).

**Supplied:** the joint kernel `P` (the correlation), marginal
weighting laws, state-contingent price/quantity/revenue/shortfall
functions, the adverse-correlation weight `κ`.
**Derived:** stationary joint law and its marginal laws, the
covariance decomposition of expected revenue, the two-state
adverse-correlation comparison at equal marginals, independence
recovery, the common-shock variance identity, the claim-price
covariance decomposition.

## Results

- `margLawL`, `margLawR`, `marginalL`, `marginalR`, `cov`,
  `Independent`: marginal laws by summation, weighted marginal
  kernels, finite covariance `E[f * g] - E[f] * E[g]`, independence
  of the two coordinates.
- `joint_stationary_exists` (stationary-law): a joint kernel on
  `S × T` has a stationary law (Stage 1110 `exists_stationary`,
  kernel supplied by name); both marginal laws are laws, and the
  left marginal is reproduced by the joint flow summed over the
  technology coordinate. Uniqueness/convergence not claimed.
- `marginalL_stochastic`: the `ν`-weighted marginal kernel is a
  Stage 1040 stochastic kernel when `ν` is a law and `P` is
  stochastic.
- `cov_decomposition` (in expectation): `E[p * Q] = E[p] * E[Q] +
  cov`; the sign of the covariance term is the whole correlation
  effect on expected operator revenue.
- `adverse_correlation` (in expectation, two-state): shifting mass
  `κ ≥ 0` onto the diagonal (high demand spending with high
  impairment, both comonotone) at unchanged marginals weakly raises
  expected shortfall `max (f s + g t - D) 0` above the independent
  law at the same marginals. Two-state rearrangement only; no
  general FKG claim.
- `independence_recovers` (stationary-law): under `Independent`,
  covariance between a demand-side and a technology-side quantity
  is zero and means multiply; in particular mean `spend * δcS` is
  the product of the Stage 1187 mean spending and the Stage 1188
  mean outflow rate. The separate-process analysis is exactly the
  independent special case.
- `common_shock_no_diversification` (in expectation): perfectly
  correlated operator shocks make aggregate capacity variance the
  single-operator variance scaled by `(card J) ^ 2`, not divided;
  pricing form Stage 598 `aggregate_discount`, ownership form
  Stage 972 `path_scale` (common proportional shocks do not move
  shares: and do not insure anyone either), both cited with named
  arguments.
- `price_cov_bridge` (in expectation): a claim on compute revenue
  over joint states is priced at expected payoff plus covariance
  with marginal utility over mean marginal utility (Stage 598
  `price_cov`, all parameters by name); nonpositive covariance
  prices at or below expected payoff: claims paying in
  high-demand states are discounted exactly when households are
  already flush.
- `expected_shortfall_mono` (in expectation): expected shortfall
  antitone in revenue (`ShockIncidence.shock_cost_mono`); an
  obligation at a share `α ≤ 1` of own revenue never falls short
  (`own_shortfall_zero`).
- `degenerate_recovers` (regression, wave discipline 5):
  covariance against a constant is zero under any law: constant
  demand or technology recovers the deterministic stages.
- `correlation_not_hedge_by_default` (NEGATIVE): equal marginals,
  equal means, adverse correlation strictly raises expected
  shortfall (`1 / 4` to `1 / 2`) and strictly lowers solvent mass
  (`3 / 4` to `1 / 2`). "Shocks average out" is false without an
  independence or negative-correlation hypothesis, which must be
  supplied, never assumed. Feeds Stage 1192.

- `witness_marginalL_stochastic`: `marginalL_stochastic` applied by
  name on `Fin 2 × Fin 2` at `ν = ![1 / 2, 1 / 2]` and constant joint
  kernel `fun _ _ => 1 / 4`.
- `marginalL_stochastic_NEGATIVE_dropping_hν` (NEGATIVE): same kernel,
  weights `ν = ![1, 1]`, dropping only `hν : Law ν`; marginal rows sum
  to `2`, so the marginal kernel is not stochastic.

12 theorems, each with `#print axioms`; no sorry/admit. Label PARTIAL
matches the formal header. Backfill additions
(`witness_marginalL_stochastic`,
`marginalL_stochastic_NEGATIVE_dropping_hν`) were not compiled in
this round and no CI verdict for them is in evidence; qualified
`#print axioms` lines are present, but their audit output is not in
evidence.

## Design corrections

- A marginal *kernel* is not determined by a joint kernel alone —
  it needs conditional weights for the other coordinate. The
  design's `marginalL (P : S × T → S × T → ℝ) : S → S → ℝ` is
  therefore `marginalL (ν : T → ℝ) (P : …)` with a supplied
  weighting law `ν` (and symmetrically `marginalR`), and the
  stationary-marginal statement in `joint_stationary_exists` is
  proved in flow form (marginal law reproduced by the summed joint
  flow) rather than as stationarity for an unweighted marginal
  kernel, which does not exist as stated.
- Design theorem 3's shortfall is stated as
  `max (f s + g t - D) 0` (demand spending plus impairment against
  a threshold `D`) rather than through Stage 1150's dated
  `shortfall`, which is a path object, not a state function; the
  supermodularity step is proved directly by case split on the
  two off-diagonal maxima. `ShockIncidence.shortfall` is used in
  `expected_shortfall_mono`.
- `degenerate_recovers` added per wave discipline 5 (constant-shock
  recovery); `marginalL_stochastic` and `expected_shortfall_mono`
  make the design's import list (`Stochastic`, `ShockIncidence`)
  load-bearing. Declaration count was 10 theorems, at the top of
  the design's 8–10 estimate, before the backfill witness/NEGATIVE
  pair brought it to 12.
- Stage 598's `D` is `CorrelatedFailure.D` and Stage 972's path is
  `ConstrainedShares.pathK`; both are cited under their true
  namespaces, with `aggregate_discount`/`price_cov`/`path_scale`
  parameters supplied by name.

## Not claimed

Uniqueness or convergence of the stationary joint law; general
FKG/rearrangement beyond two states; correlation derived from
operator or household behaviour (the joint kernel is supplied);
equilibrium price formation under correlated shocks (Stage 1191);
almost-sure statements of any kind; that dividends insure anyone
(the wage-risk NEGATIVE line is retained, not repaired); any
number about a real economy. Infrastructure for stochastic
dispatch (1191) and the restricted stochastic owner–worker economy
(1193/1196), not a closed economy: hence PARTIAL.
