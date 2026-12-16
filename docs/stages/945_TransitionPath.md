# Stage 945: TransitionPath (convergence of capital from any starting stock)

Status: PARTIAL

File: [`formal/TransitionPath.lean`](../../formal/TransitionPath.lean) (6 audited declarations; imports Mathlib, `DepreciationGolden`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

This is the first transition result for the capital stock. Take full depreciation, `δ = 1`, and
let the holder reinvest the share `α β` of output, the classical log-utility policy:

  `K_{t+1} = α A β K_t^α`, from any `K_0 > 0`.

* `path_pos`: the stock stays positive.
* `kstar_one`: with `δ = 1` the stationary stock of Stage 922 is `K* = (α A β)^(1/(1-α))`.
* `log_step`: `log K_{t+1} = log (α A β) + α log K_t`.
* `log_gap`: `log K_t - log K* = α^t (log K_0 - log K*)`. The log gap shrinks by the factor `α`
  each date, whatever the start.
* `fixed_point`: `K*` is a rest point of the path.
* `converges`: `K_t → K*` from every `K_0 > 0`.

So with this policy the economy reaches the stationary stock from any starting capital.

## Not claimed

Optimality of the policy is Stage 946 (Euler equation and transversality; sufficiency among all feasible paths is not proved). Depreciation below one and several households with unequal patience are not covered.
