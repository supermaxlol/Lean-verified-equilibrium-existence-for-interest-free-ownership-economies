# Stage 946: TransitionEuler (the transition path satisfies the household's conditions)

Status: PROVED

File: [`formal/TransitionEuler.lean`](../../formal/TransitionEuler.lean) (5 audited declarations; imports Mathlib, `TransitionPath`, `ModifiedGoldenRule`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Along the path of Stage 945, consumption is `c_t = (1 - α β) A K_t^α`, with `α β < 1`.

* `resources`: `c_t + K_{t+1} = A K_t^α` at every date. With `δ = 1` nothing is left of the old
  stock, so output splits into consumption and next-date capital.
* `cons_pos`: consumption is positive at every date.
* `euler`: `c_{t+1} = β · α A K_{t+1}^(α-1) · c_t` at every date. This is the log-utility Euler
  equation with gross return equal to the marginal product.
* `transversality`: `β^t K_{t+1} / c_t = β^t · α β / (1 - α β)`, which goes to zero.
* `cons_limit`: consumption converges to its stationary value `(1 - α β) A (K*)^α`.

So the path clears goods at every date, meets the Euler equation and transversality, and settles
at the stationary state from any start.

## Not claimed

That these conditions make the path optimal among all feasible paths (sufficiency) is not proved in this stage. Several households, depreciation below one, and wages are not covered.
