# Stage 858 — RadiiPolynomialCertifiedGE (Banach-space radii-polynomial certified equilibrium computation)

Status: PROVED

Scope check: The concrete witness certifies a root of q squared plus q minus 3; its link to an ownership market is not in the Lean. The claims below are limited to what the Lean states.


File: [`formal/RadiiPolynomialCertifiedGE.lean`](../../formal/RadiiPolynomialCertifiedGE.lean) (8 audited declarations; imports Mathlib; ported and adapted from `PaperLib.Analysis.FixedPoint.RadiiPolynomial`, The PaperLib contributors, Apache 2.0 license, with original ownership-GE bridges). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

## Why this stage

Extends Stage 226's 1D price-bracket certificate to arbitrary finite-dimensional excess-demand systems `Z : (Fin n → ℝ) → (Fin n → ℝ)` and real Banach spaces via the radii-polynomial contraction theorem, certifying existence, local uniqueness, exact coordinate error bounds, and a posteriori symmetry without floating-point approximation.

## Proved

- **Banach-space radii-polynomial fixed-point & isolated-zero theorems** (`radiiPolynomial_existsUnique_fixedPoint`, `radiiPolynomial_existsUnique_zero`, `radiiPolynomial_existsUnique_zero_of_secondDeriv`, `symm_eq_self_of_unique_zero_clm`, `existsUnique_zero_sq_sub_two_closedBall`).
- **Multidimensional certified equilibrium ball (`certified_equilibrium_ball_of_radiiPoly`)**: certifies a unique exact market-clearing vector `p* ∈ closedBall pBar r`, componentwise error bounds `|p* k - pBar k| ≤ r`, and strict price positivity `0 < p* k` whenever `r < pBar k`.
- **Certified symmetric equilibria (`certified_symmetric_equilibrium`)**: proves any contractive linear symmetry `S` (`‖S‖ ≤ 1`, `S pBar = pBar`) commuting with `Z` is automatically preserved by the certified equilibrium `S p* = p*`.
- **Concrete irrational ownership-market witness (`certified_two_state_log_crra_equilibrium`)**: certifies the exact irrational market-clearing asset price `q* ∈ closedBall (13/10) (1/100)` (`q² + q - 3 = 0`, `0 < q*`, locally unique) of a 2-state log-utility risky-asset market.

## Not claimed

- Global uniqueness outside the certified ball `closedBall pBar r`, or dynamic convergence from arbitrary initial prices.
