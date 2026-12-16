# Stage 982: GoldenCompare (the patient stock lies below the golden-rule stock)

Status: PROVED

File: [`formal/GoldenCompare.lean`](../../formal/GoldenCompare.lean) (5 audited declarations; imports Mathlib, `DepreciationGolden`, `TransitionOptimal`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

With depreciation `0 < δ`, the golden-rule stock `k_g = (αA/δ)^(1/(1-α))` is where the marginal
product equals depreciation.

* `kgold_pos`, `mpk_kgold`: `k_g > 0` and `α A k_g^(α-1) = δ`.
* `golden_max`: `k_g` maximises stationary consumption `A k^α - δ k` over all `k > 0`.
* `below_golden`: the patient stationary stock `K*_δ` (Stage 937) is strictly below `k_g`.
* `cons_below_golden`: so stationary consumption at `K*_δ` is at most that at `k_g`.

So a patient but discounting holder (`β < 1`) never over-accumulates: it stops short of the stock
that would maximise steady consumption, because waiting has a cost.

## Not claimed

Anything about paths away from the stationary state.
