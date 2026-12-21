# Stage 1198: Voluntary compute risk pool

Module: `formal/VoluntaryComputeRiskPool.lean`
Namespace: `VoluntaryComputeRiskPool`
Status: **PARTIAL**

Wave 6 (risk allocation, incomplete markets, viability). Stage 1197
priced state-contingent claims; this stage forms the pool that would
sell them, voluntarily. Membership is derived from individual
rationality against the uninsured Stage 1193 outside option, not
assumed. Funding and floor statements are *statewise*; participation
and pooling-gain statements are *in expectation* under a supplied law
`μ`; no almost-sure claim is made. Correlation `ρ` is supplied, never
assumed away: every pooling gain is a function of `ρ` with the `ρ = 1`
floor explicit.

**Supplied:** the loss/income process, correlation `ρ`, the premium
rule, the audit parameters, the per-member coordination cost.
**Derived:** the variance share and its limit, the participation
criterion, the floor-funding criterion, the honesty cap, the
pool-size trade-off, and the two NEGATIVE boundaries.

## Results

- `Pool`, `Participates`: premiums, state-contingent payouts and a
  reserve with statewise funding (`hfund`); participation as expected
  utility inside the pool at least the uninsured outside option.
- `pooling_gain_correlation` (in expectation): per-member
  loss-variance share is `ρσ² + (1-ρ)σ²/n`
  (`CorrelatedPool.share_eq`); `ρ = 0` gives `σ²/n`, `ρ = 1` gives
  `σ²` at every pool size, antitone in `n`, never below `ρσ²`, tending
  to `ρσ²` (`PoolingLimit.pv_tendsto`, with `pv` identified with
  `share` at every positive pool size).
- `participation_iff_premium_bound` (in expectation): for a
  full-insurance payout lifting income to floor `F` in every state,
  participation is exactly the premium bound `E u(y) ≤ u(F - prem)`.
  At the actuarially fair premium: the Stage 1197 state-price value
  `priceOf μ pay`: every concave-utility member participates
  (`RiskWelfare.pooling_gain`, Jensen).
- `pool_funds_floor_iff` (statewise): with payouts equal to member
  shortfalls below `F`, every member reaches at least `F` in every
  state, and statewise funding holds iff premiums plus reserve cover
  the aggregate shortfall in every state. One underfunded
  positive-mass state gives insolvent mass (Stage 1192
  `insolventMass`) at least that state's mass. Expected funding does
  not fund a statewise promise.
- `idiosyncratic_vs_aggregate` (statewise): constant aggregate income
  pools to a state-independent equal split
  (`RiskWelfare.idiosyncratic_pooled`); differing aggregate income
  leaves some member differing under every exhausting allocation
  (`RiskWelfare.aggregate_risk_uninsurable`). The common component
  must be reserved against (Stage 1199) or borne.
- `honesty_boundary` (in expectation): honest reporting optimal iff
  the hiding gain `HonestPool.gain τ N` is at most the expected fine
  `a * F` (`HonestPool.honest_optimal_iff`), with the exact cap
  `τ ≤ a * F * N / (N - 1)` (`HonestPool.cap`); at zero audit no
  positive pooling rate is truthful (`HonestPool.no_audit_no_pool`).
  The evidence leg is named, not assumed (Wave 8).
- `pool_size_tradeoff` (in expectation): marginal variance reduction
  from member `n+1` is `(1-ρ)σ²/(n(n+1))`, decreasing in `n`; against
  a constant per-member coordination cost, net benefit has a
  maximiser over `Finset.Icc 1 N`. No closed form claimed.
- `voluntary_pool_excludes_worst_risks` (NEGATIVE, in expectation):
  two types with expected payouts `a < b` at the pooled break-even
  premium `(a+b)/2`: the low-risk type violates participation and
  exits, the high-risk type participates, and after the exit any
  premium the low type would have accepted is below the `b` needed to
  fund the remaining pool. Risk-rated premiums restore participation
  for both, at the cost of redistribution.
- `pool_not_reserve` (NEGATIVE, statewise + in expectation): with
  `ρ > 0`, `σ² > 0`, variance share stays above `ρσ² > 0` at every
  pool size and any Chebyshev guarantee at level `α` forces
  `k² ≥ ρσ²/α` (`PoolingLimit.reserve_floor`); a reserveless pool
  facing a common bad state carries positive insolvent mass. Pooling
  and reserving are complements, not substitutes.

## Design corrections / deviations

1. **`Pool` carries its reserve.** The design's `hfund` referenced a
   `reserve` that was not a field of the structure. `reserve : ℝ` is
   a field; `hfund` is as designed.
2. **`Participates` income is state-contingent.** The design wrote
   `y prem : ℝ` while using `y s`; `y : S → ℝ`.
3. **Certainty equivalent and state price separated.** The design's
   "premium ≤ certainty-equivalent value of the payout claim at 1197
   state prices" conflates two distinct values. The theorem proves
   each exactly: participation iff `E u(y) ≤ u(F - prem)` (the
   certainty-equivalent bound), and participation at the fair premium
   `priceOf μ pay` under concavity. Strict gain is not claimed:
   Jensen here is weak; strictness needs strict concavity and a
   non-degenerate payout, neither supplied.
4. **Floor funding stated on plain data.** Inside `Pool`, `hfund`
   makes the underfunded case vacuous, so `pool_funds_floor_iff`
   takes premiums/payout/reserve as plain data and adds a leg showing
   a `Pool` with shortfall payouts satisfies the cover condition.
   Stage 1194 `floor_capacity` is in `min F (Y+B)` form and is cited
   in the module doc, not used in the proof; the pool-level iff and
   the `insolventMass` leg are proved directly.
5. **Selection example is risk-neutral and parametrised.** The
   two-type boundary uses `u = id` and expected payouts `a < b` under
   a general law `μ`, rather than concrete numbers or CRRA utility.
   Risk aversion would widen the low type's participation region; the
   unravelling direction is unchanged but the exact threshold is the
   risk-neutral one. Flagged, not generalised.
6. **Pool-size maximiser over `Icc 1 N`.** `share 0` is degenerate
   (division by zero), so the finite range starts at `1`.
7. **Stage 1197 import.** `StateContingentComputeClaims` was
   local-only when this stage was written; integrate 1197 before
   1198 so the import resolves. Only `priceOf` is used.

## Limits

PARTIAL: participation against the uninsured outside option;
selection is a two-type example, not a general screening equilibrium;
correlation and the premium rule are supplied, not formed in
equilibrium (Stage 1200); the honesty leg imports the reporting model
as given and names the evidence requirement without building it
(Wave 8). Not claimed: a voluntary pool forms in equilibrium; adverse
selection solved; pooling removes common-mode risk; any almost-sure
statement; any number about a real economy.

Imports: `CorrelatedPool`, `PoolingLimit`, `RiskWelfare`,
`HonestPool`, `StateContingentComputeClaims`,
`ComputeIncomeRiskSharing`, `StochasticComputeSolvency`.
Manifest, lakefile root and axiom-log entries follow CI confirmation.

## Backfill witness / NEGATIVE

Status remains **PARTIAL**; no label upgrade. The module now has
1 structure + 1 definition + 10 theorems, each theorem (and the
structure/definition) with qualified `#print axioms`.
`pooling_gain_correlation_witness` applies
`pooling_gain_correlation` by name at `n = 4`, `σ2 = 8`, `ρ = 1 / 2`,
with share `5` above the floor `4` and tending to it.
`pooling_gain_correlation_drop_hρ_NEGATIVE` keeps `n = 4`, `σ2 = 8`,
drops the named hypothesis `hρ` at `ρ = 2`, and shows the floor leg
then fails (share `14 < 16`). These additions were not compiled in
this backfill round; CI is the verdict.
