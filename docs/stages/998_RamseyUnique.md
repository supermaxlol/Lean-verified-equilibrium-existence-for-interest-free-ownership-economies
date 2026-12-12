# Stage 998: RamseyUnique (the finite-horizon optimum is unique under strictly concave utility)

File: [`formal/RamseyUnique.lean`](../../formal/RamseyUnique.lean) (6 audited declarations; imports Mathlib, `RamseyFinite`, `RamseyConcave`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx). Label: **PROVED** for the claims above.

Setting of Stage 995: resources `f(K) = A K^α + (1-δ)K`, plans `k_0, ..., k_T` from `K_0`
with `0 ≤ k_{t+1} ≤ f(k_t)`, consumption `c_t = f(k_t) - k_{t+1}`, and value
`Σ_{t<T} β^t u(c_t)`. Here `0 ≤ α ≤ 1`, `0 ≤ A`, `K_0 ≥ 0` and `β > 0`. Utility `u` is
strictly concave and nondecreasing on `[0, ∞)`. No condition on `δ` is needed.

* `fK_mid`: `f` is midpoint concave on `[0, ∞)`: `(f(a) + f(b))/2 ≤ f((a+b)/2)`.
* `feasible_nonneg`: every capital stock of a feasible plan is nonnegative.
* `midpoint_feasible`: the average of two feasible plans is feasible.
* `mid_cons_ge`: at every date the average plan consumes at least the average of the two
  consumptions.
* `cons_unique`: two optimal plans have the same consumption at every date.
* `plan_unique`: two optimal plans are equal.

The argument: if two optimal plans consumed differently at some date, their average would be
feasible and, by strict concavity of `u`, would have a value above the common optimal value.

## Not claimed

Uniqueness when `u` is only concave, or when `β = 0`. Uniqueness for log
utility, which Stage 995 does not cover. Any uniqueness result for the infinite-horizon
problem.
