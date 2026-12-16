# Stage 853 — RiskSharingContracts (default-free nonlinear risk-sharing contracts and reserve-backed floors)

Status: PROVED

File: [`formal/RiskSharingContracts.lean`](../../formal/RiskSharingContracts.lean) (8 audited declarations; imports DynamicIntegratedEconomy). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, standard axioms only, no sorryAx)

## Why this stage

Stage 847 (`DynamicIntegratedEconomy`) proved that at endogenous Stage 846 equilibrium revenues
`X d = vd p d (y j) ≥ 0`, pure linear equity `(β X, (1 − β) X)` and fixed-claim debt
`(min(F₀, X), max(X − F₀, 0))` induce opposite risk-aversion rankings at equal expected investor payout:
risk-averse operators weakly prefer linear ownership while risk-averse investors weakly prefer debt.
Here we resolve the resulting contract-design problem directly on endogenous Stage 846 revenues without
introducing defaultable fixed claims, using default-free nonlinear state-contingent sharing (`0 ≤ φ d ≤ X d`)
and funded physical-reserve floors.

## Proved

- **Unbacked default-free ceiling (`no_unbacked_safe_payoff_above_min`)**:
  for any default-free contract `φ` (`0 ≤ φ d ≤ X d` on operating states `s`), no unbacked contract can
  guarantee a constant payout `F` exceeding `X d₀` in any state `d₀ ∈ s`, and any promised floor `F > X d₀`
  suffers a strict shortfall `min F (X d₀) < F`.
- **Borch–Wilson optimality condition (`borch_wilson_default_free_foc`)**:
  every default-free contract maximising `EU_I + lw * EU_O` over differentiable utilities satisfies the
  Borch–Wilson marginal-utility ratio condition `mI (wI + φ d) = lw * mO (wO + X d − φ d)` at every
  interior state `0 < φ d < X d`.
- **Strict Pareto dominance of default-free nonlinear sharing over linear equity
  (`nonlinear_dominates_linear_on_finset`, `hetero_crra_nonlinear_dominates_linear`,
  `integrated_nonlinear_dominates_linear`)**:
  whenever operating revenues take two positive values `X d₁, X d₂ > 0` with positive weights
  `π d₁, π d₂ > 0` and investor and operator marginal-rate ratios differ at linear equity `β X` (in
  particular, for any two distinct CRRA curvatures `γI ≠ γO` and dispersed revenues `X d₁ ≠ X d₂`), there
  exists a **default-free nonlinear state-contingent ownership contract** `φ` (`0 ≤ φ d ≤ X d`) that
  **strictly improves BOTH the investor AND the operator** over `(β X, (1 − β) X)` with zero default in
  every state. Lifted directly to endogenous Stage 846 revenues `X d = vd (pg z.1) d (z.2.2.2.1 j)`.
- **Funded physical-reserve floor and sharp capacity boundary (`reserve_backed_floor_zero_default`,
  `reserve_floor_capacity_boundary`, `integrated_risk_sharing_package`)**:
  combining operating revenue `X d` with a funded physical reserve of equilibrium value
  `B d = (∑ i, h i f) * val (blockD pv d) (u f).2.1 d ≥ 0` raises the zero-default floor to `inf_d (X d + B d)`
  (strictly above the unbacked ceiling `X d₀` whenever `X d₀ < F ≤ X d₀ + B d₀`), while any promise
  `F > X d₀ + B d₀` suffers a strict shortfall `F − (X d₀ + B d₀) > 0`.

## Not claimed

- That nonlinear ownership removes aggregate physical revenue risk (it reallocates risk optimally within
  `[0, X d]`, respecting the exact physical ceiling `no_unbacked_safe_payoff_above_min`).
- That a funded physical reserve eliminates shortfalls above funded capacity `X d + B d` (the exact
  shortfall boundary is proved in `reserve_floor_capacity_boundary`).
