# Stage 947: TransitionOptimal (no feasible path does better, horizon by horizon)

Status: PROVED

File: [`formal/TransitionOptimal.lean`](../../formal/TransitionOptimal.lean) (4 audited declarations; imports Mathlib, `TransitionEuler`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 946 showed that the transition path meets the Euler equation and transversality. This
stage proves that those conditions are enough to rule out any better path.

Take any other feasible path from the same start: `k'_0 = K_0`, `k'_t > 0`, and consumption
`c'_t = A k'_t^α - k'_{t+1} > 0` at every date.

* `rpow_concave`: `a^α ≤ b^α + α b^(α-1) (a - b)` for `a, b > 0`, `0 ≤ α ≤ 1`.
* `log_diff_le`: `log x - log y ≤ (x - y) / y`.
* `gain_bound`: for every horizon `T`,
  `∑_{t ≤ T} β^t (log c'_t - log c_t) ≤ -β^T (k'_{T+1} - K_{T+1}) / c_T`.
* `gain_le_tail`: so the utility gain of any feasible path is at most `β^T · α β / (1 - α β)`.

The right side is the transversality term of Stage 946 and goes to zero. The proof uses only
concavity of `log` and of `K^α`, and the Euler equation to telescope the sum.

## Not claimed

The limit statement is Stage 948.
