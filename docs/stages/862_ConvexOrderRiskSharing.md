# Stage 862 — ConvexOrderRiskSharing (Rothschild–Stiglitz convex stochastic order and Kelly equity portfolios without debt)

Status: PROVED

File: [`formal/ConvexOrderRiskSharing.lean`](../../formal/ConvexOrderRiskSharing.lean) (8 audited declarations; imports Mathlib; ported and adapted from `PaperLib.Probability.ConvexOrder.Basic` and `PaperLib.Probability.Finance.KellyPortfolio.{Optimality,Supermartingale}`, The PaperLib contributors, Apache 2.0 license, with risk-sharing and zero-debt equity bridges). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

## Why this stage

Generalises Stage 847's finite-state spread lemma to arbitrary Borel probability measures on `ℝ` (Rothschild–Stiglitz second-order stochastic dominance) and formalises Bell–Cover–Kelly log-optimal portfolio theory strictly on the debt-free, no-shorting equity simplex.

## Proved

- **Convex order & barycentric balayage** (`IsConvexOrderLe.integral_id_eq`, `isConvexOrderLe_iff_forall_lipschitz`, `convexOrder_dirac_barycentricBalayageMeasure`).
- **Bell–Cover–Kelly Kuhn–Tucker optimality & numéraire supermartingale** (`isLogOptimalPortfolio_iff_integral_div_le_one`, `supermartingale_compoundedPortfolioWealth_div`, `integral_compoundedPortfolioWealth_div_le_one`).
- **Ownership risk-sharing & equity numéraire bridges** (`concave_utility_prefers_convex_order_smaller`, `kelly_equity_kuhn_tucker_and_numeraire`): prove universal risk-averse preference for convex-order smaller payouts at equal mean, and bundle Kuhn–Tucker optimality `∫ R_i / G(w*) dP ≤ 1` (with equality on held assets `w*_i > 0`) on the zero-debt, no-short-sale equity simplex `IsProbDist`.

## Not claimed

- Leverage, margin borrowing, or short-selling (excluded by `IsProbDist`).
