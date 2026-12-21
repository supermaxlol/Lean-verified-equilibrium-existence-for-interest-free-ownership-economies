# Stage 1194: Compute income risk sharing

Module: `formal/ComputeIncomeRiskSharing.lean`
Namespace: `ComputeIncomeRiskSharing`
Status: **PARTIAL**

Wave 5 (stochastic ownership economy, milestone C). The retained
NEGATIVE line of the wave is that ownership shares do not insure wage
risk. This stage proves what would share compute-economy income risk —
state-contingent transfers and nonlinear default-free contracts: and
where the boundary lies. Contract statements are *statewise*, welfare
comparisons are *in expectation* under a supplied law, and no
almost-sure claim is made (Wave 5 has no measure on histories).
Dividends are never phrased as insurance.

**Supplied:** the household income process (wage plus dividend by
state), the law / state weights, utilities and curvatures, contract
weights, the reserve path. **Derived:** the Borch condition,
nonlinear-over-linear dominance, the insurability criterion, the
convex-order/Jensen ranking, floor capacity, the NEGATIVE boundaries.
Nothing about the shock law is derived.

## Results

- `Income`, `Transfer`, `Balanced`: income and transfer processes by
  household and state; balance is statewise (transfers sum to zero in
  every state, not merely in expectation).
- `borch_compute_income` (statewise): interior optimal default-free
  sharing of aggregate income has proportional marginal utilities
  (Stage 853 `borch_wilson_default_free_foc`, aggregate income as
  revenue, named arguments throughout).
- `nonlinear_dominates_linear_income` (in expectation): dispersed
  positive aggregate income and distinct CRRA curvatures give a
  default-free nonlinear contract strictly Pareto-dominating linear
  equity sharing (Stage 853 `hetero_crra_nonlinear_dominates_linear`).
- `wage_risk_insurable_only_contingently` (headline): the transfer
  `τ s = c₀ - w s` makes consumption constant and covaries with the
  wage by minus the wage variance, hence non-positively (Stage 1189
  `cov`); conversely any consumption-smoothing transfer must move by
  minus the wage difference across states, and any state-independent
  (share-only) transfer leaves consumption state-dependent. The exact
  complement of the retained wage-risk NEGATIVE.
- `convex_order_ranking` (in expectation): convex-order-smaller shared
  law is weakly preferred by every concave utility at equal mean
  (Stage 862 `concave_utility_prefers_convex_order_smaller`), and the
  Jensen gap (Stage 450 `expected_jensen`) signs the cost of unshared
  risk.
- `floor_capacity` (statewise): floor `F` is delivered with zero
  default iff within worst-state income plus reserve (Stage 853
  `reserve_backed_floor_zero_default`,
  `reserve_floor_capacity_boundary`); a two-state example solvent in
  expectation (Stage 1192 `ExpectedSolvent`) is still short in the bad
  state: expected funding does not fund the floor.
- `log_benchmark` (in expectation): proportional-to-shares sharing is
  efficient for log households under a common belief (Stage 1046
  `equilibrium_efficient`), and is a knife-edge: at curvature `σ ≠ 1`
  some price moves the optimal share off `θ` (Stage 1178
  `log_not_generic`).
- `aggregate_risk_unshareable` (NEGATIVE, statewise): balanced
  transfers reallocate aggregate income; if it falls in a state, some
  household consumes less there. Sharing is not removal.
- `linear_equity_not_insurance` (NEGATIVE): linear payouts covary with
  the dividend pool at rate `β` (Stage 1189 `cov` scaling), the signed
  example has strictly positive wage–dividend covariance, and comoving
  wages and dividends make the consumption gap exceed the wage gap.
- `wageBillOfStochGE`, `wage_bill_risk_sharing_on_stochGE`
  (composition): the aggregate wage bill of a Stage 1193 economy is
  read at the constant history of each state. Stage 1193
  `clearing_every_history` gives it as the wage share of output.
  The headline insurability criterion is applied to that process.
  A contingent transfer makes the sum constant. A state-independent
  transfer does not.
- `constant_income_no_risk` (regression): constant income, zero
  transfers, constant consumption: the deterministic economy as the
  degenerate case.
- `headline_witness` (backfill witness, not compiled in this round,
  no CI verdict in evidence): `wage_risk_insurable_only_contingently`
  applied by name at the uniform law on `Fin 2`, wage `![1, 3]`,
  `c₀ = 2`, stating the full headline conclusion.
- `hμ_drop_NEGATIVE` (backfill NEGATIVE, not compiled in this round,
  no CI verdict in evidence): same wage and `c₀`, dropping the named
  hypothesis `hμ` (`MarkovStationary.Law μ`) at `μ = ![-1, 2]`; the
  covariance leg fails (covariance `8 > 0`). Third NEGATIVE boundary,
  after `aggregate_risk_unshareable` and
  `linear_equity_not_insurance`. Label remains **PARTIAL**, aligned
  with the formal header; manifest/axiom-log counts follow CI
  confirmation.

## Design corrections / deviations

1. **Stage 1193 composition.** `StochasticWorkerOwnerGEPartialDepreciation`
   is imported. The aggregate wage bill is bound in
   `wage_bill_risk_sharing_on_stochGE`. The household income process
   still enters as a supplied object (`Income`). The household wage
   and dividend split is not derived here.
2. **`Balanced` drops the design's law argument.** The design wrote
   `Balanced (μ : S → ℝ) (τ)` but balance is statewise and `μ` was
   unused in the body; the definition here takes only `τ`.
3. **Convex-order relation supplied.** Stage 862's interface is over
   measures on `ℝ`; constructing the shared/unshared laws from a finite
   transfer rule is not in that interface, so `IsConvexOrderLe μs μu`
   enters as a hypothesis in `convex_order_ranking`, flagged in the
   module doc. The Jensen leg is fully finite-state.
4. **Two-party Borch.** Stage 853's contract is two-sided; it is applied
   to aggregate income as designed. A many-household Borch system is not
   separately derived (named in Status).
5. Curvatures in the Stage 853 citation are renamed `σI, σO` (853 writes
   `γI, γO`; `γ` is the compute exponent in this wave).

## Limits

PARTIAL: contract characterisation given the income process. Existence
of the optimal contract is assumed in the Borch leg (first-order
condition at an interior optimum); equilibrium formation of the contract
market is Wave 6 (1197–1198). Not claimed: dividends insure wages (the
opposite is proved), aggregate risk diversifiable inside the economy,
any almost-sure statement, any number about a real economy.

Imports: `RiskSharingContracts`, `ConvexOrderRiskSharing`,
`StochasticExistence`, `ExpectedWelfare`, `CorrelatedComputeShockLaw`,
`StochasticComputeSolvency`, `CRRAComputeHouseholds`,
`StochasticWorkerOwnerGEPartialDepreciation`. Manifest,
lakefile root and axiom-log entries follow CI confirmation.
