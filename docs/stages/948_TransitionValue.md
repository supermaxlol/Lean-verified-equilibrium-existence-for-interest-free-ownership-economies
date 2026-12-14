# Stage 948: TransitionValue (the transition path is optimal)

Status: PROVED

File: [`formal/TransitionValue.lean`](../../formal/TransitionValue.lean) (3 audited declarations; imports Mathlib, `TransitionOptimal`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

* `log_cons`: `log c_t = log ((1 - α β) A) + α log K_t`.
* `value`: discounted log utility along the path converges, to
  `V = a / (1 - β) + α g / (1 - α β)`, where `a = log ((1 - α β) A) + α log K*` and
  `g = log K_0 - log K*`. So the value is affine in `log K_0` with slope `α / (1 - α β)`.
* `optimal`: if another feasible path from the same `K_0` has discounted log utility converging to
  `U'`, then `U' ≤ V`.

Together with Stages 945 and 946: from any starting capital, the reinvestment policy `K_{t+1} =
α β A K_t^α` is optimal for a log-utility planner with full depreciation, clears goods at every
date, and converges to the stationary stock.

## Not claimed

Depreciation below one, several households, and paths whose utility sums do not converge.
