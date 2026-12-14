# Stage 979: RamseyConcave (resources with partial depreciation are concave in capital)

Status: PROVED

File: [`formal/RamseyConcave.lean`](../../formal/RamseyConcave.lean) (2 audited declarations; imports Mathlib, `TransitionOptimal`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

With depreciation `0 ≤ δ`, capital `K` yields the resources `f(K) = A K^α + (1 - δ) K` for
consumption and next period's capital: `c_t + K_{t+1} = f(K_t)`, that is
`K_{t+1} = (1-δ)K_t + I_t` with investment `I_t = A K_t^α - c_t`.

* `fK_concave`: `f(a) ≤ f(b) + R(b)(a - b)` for `a, b > 0`, where `R(b) = 1 - δ + α A b^(α-1)`
  is the gross return of Stage 937. So `R` is the slope of `f`, and `f` lies below each tangent.
* `fK_pos`: `f(K) > 0` for `K > 0` and `δ ≤ 1`.

This is the only property of technology that Stage 980 uses.

## Not claimed

Existence of an optimal path from an arbitrary start.
