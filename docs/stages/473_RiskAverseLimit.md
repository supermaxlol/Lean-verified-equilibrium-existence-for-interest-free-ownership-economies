# Stage 473: the limit of the risk-averse holdings dynamic

Status: PROVED

File: [`formal/RiskAverseLimit.lean`](../../formal/RiskAverseLimit.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 12 clean audits, no sorryAx).

## Setup
Stage 467: under pure pro-rata payout, mean-variance contributors (risk penalty `v`, cost `κ`) add `θx_i/(κ + v x_i²)` to their holdings, and for `v ≤ κ` the larger-to-smaller holdings ratio never rises. Open were strict decrease, the limit, and `v > κ`.

## Results
- `core`, `step_contract`: one step contracts the excess ratio: `r' − 1 ≤ (r − 1)(1 − 2θv x_i² / ((N(κ+v) + θ)(κ+v)))`, with `r = u_j/u_i ≥ 1`.
- `strict_ratio_step`: if `θ, v > 0` and `u_i < u_j`, the ratio falls strictly.
- `sum_step_le`, `sum_iter_le`: total holdings grow by at most `θ/κ` per date.
- `share_lower`: when `v ≤ κ`, every share stays at least `u_i/(n Σu)`.
- `contract_tendsto`: if `a_{t+1} ≤ a_t(1 − b_t)`, `a ≥ 0` and `b_t ≥ c/(t+1)` with `c > 0`, then `a_t → 0`.
- `ratio_tendsto_one`, `share_tendsto`: if `θ > 0` and `0 < v ≤ κ`, every ratio tends to 1 and every share to `1/n`.
- `order_reversal`: for `v > κ` the order of holdings can reverse in one step (`θ = κ = 1`, `v = 9`, holdings `1/60, 1/30` become `11/60, 10/60`).

## Reading
Risk aversion alone equalises ownership in the long run under pure pro-rata payout. With `v = 0` ratios are frozen (467). For `v > κ` the monotonicity argument fails because the order of holdings can flip.

## Open
- The rate of convergence beyond the harmonic bound.
- The limit for `v > κ` under pure pro-rata payout (`lam = 0`). Stage 479 covers `v > κ` only when `lam > 0`.

Four tests: `share_tendsto_witness` applies `share_tendsto` and `strict_ratio_step` at `θ=κ=1`, `v=1/2`, holdings `(1,3)`: household 0's share tends to `1/2` and the ratio falls strictly below `3` at once. `share_tendsto_NEGATIVE` keeps `κ, v` and the holdings and drops the named hypothesis `hθ` (`0 < θ`) at `θ=0`: the share stays at `1/4`. Composition: the one-step ratio behaviour is stage 467's, contracted here via `contract_tendsto`. Hollow: frozen share `1/4` and limit `1/2` are computed and distinct.
