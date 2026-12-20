# Stage 862 — ConvexOrderRiskSharing (Rothschild–Stiglitz convex stochastic order and Kelly equity portfolios without debt)

Status: PROVED

File: [`formal/ConvexOrderRiskSharing.lean`](../../formal/ConvexOrderRiskSharing.lean) (10 audited declarations; imports Mathlib; ported and adapted from `PaperLib.Probability.ConvexOrder.Basic` and `PaperLib.Probability.Finance.KellyPortfolio.{Optimality,Supermartingale}`, The PaperLib contributors, Apache 2.0 license, with risk-sharing and zero-debt equity bridges). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Generalises Stage 847's finite-state spread lemma to arbitrary Borel probability measures on `ℝ` (Rothschild–Stiglitz second-order stochastic dominance) and formalises Bell–Cover–Kelly log-optimal portfolio theory strictly on the debt-free, no-shorting equity simplex.

## Proved

- **Convex order & barycentric balayage** (`IsConvexOrderLe.integral_id_eq`, `isConvexOrderLe_iff_forall_lipschitz`, `convexOrder_dirac_barycentricBalayageMeasure`).
- **Bell–Cover–Kelly Kuhn–Tucker optimality & numéraire supermartingale** (`isLogOptimalPortfolio_iff_integral_div_le_one`, `supermartingale_compoundedPortfolioWealth_div`, `integral_compoundedPortfolioWealth_div_le_one`).
- **Ownership risk-sharing & equity numéraire bridges** (`concave_utility_prefers_convex_order_smaller`, `kelly_equity_kuhn_tucker_and_numeraire`): prove universal risk-averse preference for convex-order smaller payouts at equal mean, and bundle Kuhn–Tucker optimality `∫ R_i / G(w*) dP ≤ 1` (with equality on held assets `w*_i > 0`) on the zero-debt, no-short-sale equity simplex `IsProbDist`.

## Not claimed

- Leverage, margin borrowing, or short-selling (excluded by `IsProbDist`).

## Witness and NEGATIVE (backfill)

Added in this backfill round: `concave_utility_prefers_convex_order_smaller_witness` applies `concave_utility_prefers_convex_order_smaller` by name at the explicit parameters `μ = Measure.dirac 0`, `ν = barycentricBalayageMeasure (-1) 0 1`, `u x = -|x|`; `concave_utility_prefers_convex_order_smaller_NEGATIVE` is the same pair of measures dropping the single named hypothesis `hu_conc : ConcaveOn ℝ Set.univ u` (`u x = x ^ 2`, convex order and both integrabilities retained), where the expected-utility conclusion fails (`1 ≤ 0` is false). Qualified `#print axioms` lines were added for both new declarations (audited count 8 → 10). No existing statement was weakened or changed. **Label mismatch flagged:** the formal header carries no `Status:` label, so the note label **PROVED** cannot be aligned to a formal-header label; it is left unchanged and not upgraded.
