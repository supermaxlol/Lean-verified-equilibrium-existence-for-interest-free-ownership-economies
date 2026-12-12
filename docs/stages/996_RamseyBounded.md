# Stage 996: RamseyBounded (capital stays bounded, and an optimal infinite-horizon path exists for bounded utility)

File: [`formal/RamseyBounded.lean`](../../formal/RamseyBounded.lean) (7 audited declarations; imports Mathlib, `RamseyFinite`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx). Label: **PROVED** for the claims above.

Resources `f(K) = A K^α + (1-δ)K` (Stage 979) with `0 ≤ α < 1`, `A > 0` and `0 < δ ≤ 1`. Let
`Kbar = (A/δ)^(1/(1-α))`. This is the stock at which gross output just replaces depreciation:
`A Kbar^α = δ Kbar`. Write `M = max(K_0, Kbar)`.

* `kbar_fixed`: `A Kbar^α = δ Kbar`, so `f(Kbar) = Kbar`.
* `fK_le_max`: for `0 ≤ K ≤ M`, `f(K) ≤ M`.
* `capital_bounded`: every feasible plan of Stage 995 from `K_0 ≥ 0` has `0 ≤ k_t ≤ M` at
  every date, whatever the horizon.
* `inf_bounded`: the same holds for infinite plans `k_0 = K_0`, `0 ≤ k_{t+1} ≤ f(k_t)` for
  all `t`: `0 ≤ k_t ≤ M`.
* `cons_bounded`: on such a plan consumption `c_t = f(k_t) - k_{t+1}` satisfies
  `0 ≤ c_t ≤ M`.
* `inf_compact`: the set of infinite plans is compact in the product topology on `ℕ → ℝ`.
* `exists_optimal_inf`: let `u` be continuous and bounded, `|u| ≤ B`, and `0 ≤ β < 1`. Then
  some infinite plan maximizes `Σ_t β^t u(c_t)` among all infinite plans.

The value is continuous on plans because each term is continuous and the terms are bounded by
the summable sequence `β^t B`.

## Not claimed

Existence for unbounded utility, such as log or CRRA utility; the bound
`B` on `u` is used in the continuity step. Uniqueness of the infinite-horizon optimum. Any
Euler equation or transversality condition for it. Any link to the finite-horizon optimum of
Stage 995 as the horizon grows.
