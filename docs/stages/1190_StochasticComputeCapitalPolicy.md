# Stage 1190 — Stochastic compute capital policy

Module: `formal/StochasticComputeCapitalPolicy.lean`
Namespace: `StochasticComputeCapitalPolicy`
Status: **PARTIAL**

Wave 5 (stochastic ownership economy, milestone C). Stage 1187 made
compute demand a Markov process and Stage 1188 made technology
state-contingent; this stage is the policy leg: a Markov replacement
rule `π s Kc`, the state-contingent gross return on compute claims
`grossReturnC p q tech s = 1 - δcS tech s + p / q` (Stage 1182
`computeReturn` at the realised outflow rate), the stochastic Euler
equation, the precautionary replacement motive, a pathwise invariant
band, and the portfolio leg under return risk. Quantifiers are kept
separate per wave discipline: pathwise (every history), in
expectation (Stage 1040 one-step `expect`), statewise. No
almost-sure claim. Curvature is `σ` throughout; Stage 1111 writes it
`γ`, renamed explicitly at every citation (`γ` in this wave is the
Stage 1167 compute exponent, appearing here only inside Stage 1182's
`grossReturn`).

**Supplied:** Stage 1188 `TechShock` (kernel, productivity,
depreciation split by state), prices `p q`, discount `β`, curvature
`σ`, the policy `π` or its bounds, Stage 1111 `Hyp` packages for the
risky and sure return profiles. Nothing about the shock law is
derived. **Derived:** admissibility, Euler equation and log collapse,
precautionary buffer sign, invariant band, replacement trichotomy
with mean-rule shortfall, expected weighted portfolio equalisation,
the NEGATIVE boundaries, degenerate regression.

## Results

- `Policy`, `stepKc`, `grossReturnC`, `pathKc`: Markov policy,
  one-step transition, state-contingent compute return, policy path.
  No new kernel, expectation or admissibility definition (Stage 1040
  language only).
- `policy_admissible` (pathwise): Markov policy composed with an
  admissible stock process is `Admissible` (Stage 1040
  `markov_admissible`, `admissible_comp`); a rule differing on two
  histories agreeing up to `t` is not admissible — future-peeking
  rules are non-implementable.
- `stochastic_euler_compute` (in expectation): proportional next
  consumption `c' s' = β * grossReturnC p q tech s' * c` makes the
  Euler integrand the constant `1 / β`, so
  `β * expect P (fun s' => grossReturnC p q tech s' * (c / c' s')) s = 1`
  under every kernel (Stage 1123 `owner_euler` mechanism, restated
  as the goods-capital benchmark); constant consumption growth `g`
  satisfies Euler iff `g = β * expect P (grossReturnC p q tech) s`.
  Log collapse: Stage 1108 `euler_iff` (share `α * β` whatever the
  kernel) and Stage 1178 `savingShare` at `σ = 1` equals `β`.
- `precautionary_replacement` (headline, in expectation): cashes
  Stage 1178 `precautionary_bridge`. `σ > 1` saves at least the
  sure-return rate at equal mean facing the risky compute return,
  `σ < 1` reverses it (Stage 1111 `precautionary` /
  `risk_lowers_saving`, curvature renamed); the gap times funds is a
  derived precautionary replacement buffer, not a supplied reserve.
  The sure profile is the constant expected compute return.
- `band_invariant_compute` (pathwise): outflow rates in
  `[δlo, δhi] ⊂ (0, 1)` and policy investment in `[Ilo, Ihi]`,
  `0 ≤ Ilo`, make `[Ilo / δhi, Ihi / δlo]` invariant on every
  history; capital neither vanishes (if `Ilo > 0`) nor explodes.
  Linear-contraction form of Stage 1108's `band_invariant` argument;
  tightness input for Stage 1195.
- `replacement_policy_trichotomy` (pathwise): Stage 1150
  `trichotomy` under the policy against Stage 1188 `requiredS`;
  mean-depreciation rule shortfall is exactly
  `(δcS tech s - δbar) * Kc`, positive exactly in above-mean states
  (Stage 1188 NEGATIVE quantified at policy level).
- `portfolio_under_risk` (in expectation): equalisation of expected
  marginal-utility-weighted returns, equivalently zero expected
  weighted gap; statewise compute dominance carries to weighted
  returns; state-independent compute return collapses to Stage 1182
  `portfolio_optimal` return equalisation.
- `no_statewise_return_equalisation` (NEGATIVE, statewise): flipped
  return ranking across two states forces opposite corners
  (Stage 1182 `corner_characterisation`); no single allocation is
  optimal in both states. Equalisation survives only in expectation.
- `fixed_replacement_suboptimal` (NEGATIVE, in expectation): fixed
  sure-mean-calibrated rule leaves a nonnegative precautionary gap
  for `σ > 1`, strict conditional on a strict saving-rate gap
  (Stage 1111's inequality is weak; strictness not claimed
  outright), with the Stage 1111 `moment_ge` moment gap at the
  compute return underneath. Extends Stage 1177
  `fixed_share_suboptimal`.
- `degenerate_regression`: constant outflow rate recovers the
  deterministic Stage 1147/1182 transition and return; `δcS` at a
  fixed state is Stage 1147 `δc` at constant rate paths.
- `witnessTech`, `headline_witness` (backfill witness, not compiled
  in this round, no CI verdict in evidence):
  `precautionary_replacement` applied by name at two states, uniform
  kernel, wear `0`/`1 / 2` (compute returns `1`, `1 / 2` at
  `p = 0`, `q = 1`), `β = 1 / 8`, `σ = 2`, `F = 8`, state `0`, both
  `Hyp` packages stated and proved (`κ = 3 / 16` risky, `1 / 6`
  sure).
- `hF_drop_NEGATIVE` (backfill NEGATIVE, not compiled in this
  round, no CI verdict in evidence): same model, dropping the named
  hypothesis `hF` (`0 ≤ F`) at `F = -8`; the precautionary buffer
  leg fails, the saving-rate gap being strict. Third NEGATIVE
  boundary, after `no_statewise_return_equalisation` and
  `fixed_replacement_suboptimal`. Label remains **PARTIAL**, aligned
  with the formal header; manifest/axiom-log counts follow CI
  confirmation.

## Built on

Stage 1040 (`Stochastic`, `expect`, `expect_const`, `expect_smul`,
`expect_mono`, `Admissible`, `markov_admissible`,
`admissible_comp`), Stage 1108 (`euler_iff`), Stage 1111
(`precautionary`, `risk_lowers_saving`, `moment_ge`, `sure`, via
Stage 1178 `precautionary_bridge`, `savingShare`), Stage 1123
(`owner_euler`), Stage 1147 (`δc`), Stage 1150 (`required`,
`shortfall`, `trichotomy`), Stage 1182 (`computeReturn`,
`portfolioValue`, `portfolio_optimal`, `corner_characterisation`),
Stage 1188 (`TechShock`, `δcS`, `requiredS`). All citations with
section-implicit parameters supply named arguments.

## Status and limits

PARTIAL: policy characterisation, not general equilibrium existence.
Prices and kernel supplied; no equilibrium price process solved.
Optimality is characterised through the Euler equation and the
Stage 1111 saving rate, not derived from a Bellman problem for
compute wealth (no such value function in the repo yet); the
log/proportional policy is Euler-exact under every kernel, and a
general interior-optimal-implies-Euler implication is not claimed.
The precautionary buffer inherits Stage 1111's weak inequality. The
invariant band needs supplied investment bounds. No stationary law
for the stock (Stage 1195), no stochastic GE (Stage 1196).
Dividends and reserves are not insurance. No claim about real
hardware or real depreciation rates.
