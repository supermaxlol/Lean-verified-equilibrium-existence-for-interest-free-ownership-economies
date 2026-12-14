# 742 NegishiPrice (D1: price step and assembled A3 equilibrium)

Status: PARTIAL

File: [`formal/NegishiPrice.lean`](../../formal/NegishiPrice.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 1 linter warning, not errors).

Built only from existing theorems (nothing new mathematically in (i)):
- (i) `price_step`: at any maximiser of 738's weighted planner with reserve income, prices `q_j > 0` exist with
  income-adjusted reservation prices `resvY ≤ q_j`, equality on held issues, and supply clearing. Proof = 490
  `sel_exists` pattern: 738 `planner_vi_y` restricted to one column, then 490 `column`.
- (ii) `phi_le_one`: spending share ≤ 1.
- (iii) `a3_equilibrium`: if spending shares at planner maximisers are bounded below by `phimin > 0`, then weights,
  prices and holdings exist with feasibility, positive prices, first-order conditions, clearing and every
  household's budget `Σ_j q_j u_hj = S_h`. Weights: 737 `weights_exist` (Brouwer, harfe/fixed-point-theorems-lean4,
  MIT) fed with 738 `negishi_shares_continuous` (weights extended to all of ℝ^H by flooring at `S`); budget: 737
  `negishi_budget`.

Still OPEN: the floor `phimin ≤ Φ_h`. 490's wealth floor bounds `W + y`, not `W`; a household whose reserve income
is large relative to its savings may hold nothing at low weight (Φ_h = 0), so a uniform floor over ALL weights can
fail. Likely route (new math, not attempted): only the top face of the weight box needs `w̄_h Φ_h(w) ≥ S_h`
(planner marginal value `w_h π R / y_h` grows without bound in `w_h` while marginal cost is bounded), then a
Brouwer/KKM argument on a box whose upper faces point inward.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 747, 748, 749: uniform floor replaced by face condition, then derived from primitives.
- Nothing in this note stays OPEN.
