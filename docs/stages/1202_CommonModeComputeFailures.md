# Stage 1202: CommonModeComputeFailures

Wave 6 (risk allocation, incomplete markets, viability). Diversification
arguments made one instrument at a time: dispatch redundancy (Stage 1191),
pooling (`CorrelatedPool`), reserves (Stage 1199): each assume the failures
diversified are not the same failure. This stage makes the shared component
explicit: a common impairment factor `g s` scales every operator's capacity
by the same `(1 - g s)`, so aggregate capacity is headline capacity times
`(1 - g s)` and no rearrangement of operators, pool shares or dispatch
priorities touches that factor. Correlation `ρ`, the joint law and the
common factor are supplied assumptions about the world; deriving correlation
from primitives is attestation territory (Stage 1221), not claimed here.

**Status: PARTIAL** (per design). 3 definitions + 10 theorems (2 private
covariance lemmas), each theorem with `#print axioms`; no sorry/admit.
Characterisations given a supplied common factor, joint law and correlation.
Endogenous operator entry under common-mode pricing and joint optimisation
of redundancy with reserve/pool design are named open (Stages 1204–1206).

## Imports

`CorrelatedComputeShockLaw` (Stage 1189: `cov`, `adverse_correlation`,
`correlation_not_hedge_by_default`, `degenerate_recovers`), `CorrelatedPool`
(`share_eq`, `floor`, `perfect`, `independent`), `CorrelatedFailure` (`D`,
`phi`, `price`, `sum_price`, `price_cov`, `aggregate_discount`),
`StochasticComputeDispatch` (Stage 1191: `dispatchS`, `meanS`,
`shortfallMass`, `flexibility_value`), `ComputeReserveOptimization`
(Stage 1199: `reserveCost`, `correlation_raises_cost_not_reserve`). Stage
1198's voluntary pool and Stage 1201's incidence accounting are not in
`formal/` at integrateding time (1198 integrated directory empty, 1200 integrated-only,
1201 not started) and are not cited; pool payout/premium forms are supplied
explicitly instead. All section-implicit citations supply named arguments.

## Definitions

- `capCommon cap g j s = cap j * (1 - g s)`: proportional common
  impairment, same factor for every operator.
- `aggCommon cap g s = ∑ j, capCommon cap g j s`.
- `shortCommon cap g M s = max (M s - aggCommon cap g s) 0`: Stage 1191
  `shortfallMass` integrand form.

## Theorems

1. `common_mode_shortfall`: aggregate capacity is exactly
   `(∑ j, cap j) * (1 - g s)`; shortfall mass is monotone in the common
   component pointwise; at equal marginals the Stage 1189 adverse diagonal
   shift weakly raises expected shortfall (`adverse_correlation`).
2. `redundancy_bounded_by_correlation`: variance share splits as
   `ρ * σ2 + (1 - ρ) * σ2 / n` (`share_eq` rearranged), never below the
   floor `ρ * σ2` (`floor`), total gain from operator count at most
   `(1 - ρ) * σ2`; state-contingent dispatch weakly beats fixed dispatch in
   mean cost (`flexibility_value`). The design's "flexibility value → 0 as
   `ρ → 1`" is stated as the exact `(1 - ρ)` factor on the variance leg: no
   result in the base links the dispatch cost gap to `ρ`, so the legs are
   side by side, not fused: recorded as a correction.
3. `pool_and_dispatch_fail_together`: at constant demand, maximal common
   impairment is simultaneously maximal shortfall, maximal pool payout
   (supplied as the shortfall) and minimal premium income (supplied as a
   constant minus the shortfall), with positive shortfall mass when that
   state has positive law mass; payout covaries non-negatively with
   shortfall, premium income at exactly minus the shortfall variance.
   Diversification across instruments sharing the factor is illusory, signed.
4. `failure_pricing`: operator revenue claims sell strictly below total
   expected payoff (`aggregate_discount`), prices sum to `W - m`
   (`sum_price`), each price carries its covariance term (`price_cov`): the
   common component is what is priced.
5. `attester_common_mode`: recognition error `a * g s` covaries with
   shortfall at exactly `a * (∑ j, cap j) * cov μ g g ≥ 0` when shortfall is
   positive in every state (shortfall then affine in `g`): receipts are
   wrong where capacity is impaired. Bridge to Wave 8; full ESC treatment
   is Stage 1221, not claimed.
6. `more_operators_not_more_safety` (NEGATIVE): at `ρ = 1` the variance
   share is `σ2` for every operator count (`perfect`); headline capacity
   overstates state capacity by exactly `(∑ j, cap j) * g s`; aggregate
   variance under a common capacity state is `(card J) ^ 2` times the
   single-operator variance. The last is the variance leg of Stage 1189
   `common_shock_no_diversification`, proved directly: that theorem bundles
   pricing/ownership hypotheses (a `psi = 0` clearing condition among them)
   this stage does not need, so citing it would import unproved-in-context
   premises: recorded as a correction.
7. `independence_assumption_understates_reserve` (NEGATIVE): reserve cost
   under the adversely correlated law dominates reserve cost under
   independence at the same marginals at every reserve level (Stage 1199
   `correlation_raises_cost_not_reserve`); strict in the Stage 1189 example:
   expected shortfall `1 / 4` vs `1 / 2`, solvent mass `3 / 4` vs `1 / 2`,
   identical marginals and means (`correlation_not_hedge_by_default`).
8. `degenerate_recovers`: zero common factor is headline capacity exactly,
   covariance against a constant vanishes (Stage 1189
   `degenerate_recovers`), `ρ = 0` is the independent share `σ2 / n`
   (`independent`).

## Supplied vs derived

Supplied: capacities, common factor `g`, demand, law `μ`, `ρ`/`σ2`, pool
payout/premium forms, attester error proportionality. Derived: aggregate
identity, shortfall monotonicity, redundancy floor and gain bound, joint
failure coincidence and covariance signs, pricing discount legs, attester
covariance, operator-count invariance at `ρ = 1`, reserve-cost dominance.

## Not claimed

Any estimate of `ρ` or `g` for a real fleet; that proportional impairment
is the only common-mode form; that redundancy is worthless: its value is
capped by `(1 - ρ) * σ2`, large when `ρ` is small. Manifest/lakefile/
axiom-log entries follow CI confirmation.

## Backfill audit

Witness: `redundancy_bounded_by_correlation_witness` applies
`redundancy_bounded_by_correlation` by name at `n = 2`, `σ2 = 4`,
`ρ = 1 / 2`: variance share exactly `3`, above the common floor `2`,
gain within `(1 - ρ) * σ2 = 2`. NEGATIVE:
`redundancy_bounded_by_correlation_NEGATIVE` drops the single named
hypothesis `hρ` (`ρ ≤ 1`) in the same model (`hn`, `hσ` retained); at
`ρ = 2` the floor leg `8 ≤ share = 6` fails. Both carry qualified
`#print axioms`. Label: PARTIAL, retained, not upgraded. Not compiled
in this backfill round; no CI verdict in evidence.
