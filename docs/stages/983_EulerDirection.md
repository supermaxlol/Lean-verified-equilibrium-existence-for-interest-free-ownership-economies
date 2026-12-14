# Stage 983: EulerDirection (which way consumption moves along an Euler path)

Status: PROVED

File: [`formal/EulerDirection.lean`](../../formal/EulerDirection.lean) (5 audited declarations; imports Mathlib, `RamseySufficient`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Setting of Stage 980, with `0 ≤ δ` and `0 < β < 1`.

* `mpk_anti`: the marginal product `α A K^(α-1)` strictly falls as `K` rises.
* `beta_R_gt_iff`: for `K > 0`, `β R(K) > 1` exactly when `K < K*_δ`.
* `beta_R_lt_iff`: `β R(K) < 1` exactly when `K > K*_δ`.
* `cons_rises_iff`: along any path that satisfies the Euler equation with positive consumption,
  consumption rises from `t` to `t+1` exactly when `k_{t+1} < K*_δ`.
* `cons_falls_iff`: and falls exactly when `k_{t+1} > K*_δ`.

So below the patient stock the holder postpones consumption and builds capital; above it, it
consumes more now. This is the direction field of the Ramsey phase diagram.

## Not claimed

That an Euler path from a given `K_0` converges to `K*_δ` (the saddle path is not constructed here).
