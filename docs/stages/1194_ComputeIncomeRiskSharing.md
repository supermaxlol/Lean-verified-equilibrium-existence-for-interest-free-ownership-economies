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
- `constant_income_no_risk` (regression): constant income, zero
  transfers, constant consumption: the deterministic economy as the
  degenerate case.

## Design corrections / deviations

1. **Stage 1193 integrated but not imported here; binding is OPEN.** No `StochasticWorkerOwnerGEPartialDepreciation`
   module in `formal/` and no integrated in `integrateds/1193/` at integrateding time,
   so the design's "1193 income processes" import could not be honoured.
   The income process enters as a supplied object (`Income`) and the
   insurability criterion is stated for an arbitrary wage process; when
   1193 lands, its wage/dividend processes instantiate `w` and `y`
   directly. The complementarity with
   `ownership_does_not_insure_wage_risk` is therefore stated, not
   joined by import.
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
`StochasticComputeSolvency`, `CRRAComputeHouseholds`. Manifest,
lakefile root and axiom-log entries follow CI confirmation.
