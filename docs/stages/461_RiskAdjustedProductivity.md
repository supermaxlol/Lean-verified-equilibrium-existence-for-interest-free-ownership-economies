# Stage 461: risk-averse contributors and the stationary infinite horizon

Status: PROVED

File: [`formal/RiskAdjustedProductivity.lean`](../../formal/RiskAdjustedProductivity.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 7 clean audits).

## Setup
- As in stage 454, a household bearing fraction `α` of its contribution's risk pays a risk cost `vα²c²/2`.
- It contributes `c* = θα/(κ + vα²)`.

## Results
- `rs_closed`: risk-adjusted surplus per household is `θ²α(2−α)/(2(κ + vα²))`.
- `rs_no_risk`: with `v = 0` this is stage 460's surplus.
- `rs_beats_pro_rata`: every `α < 1` with `κ(1−α) < 2vα` (that is, `α > κ/(κ+2v)`) gives strictly higher risk-adjusted surplus than pro rata (`α = 1`).
- `rs_not_beat`: if `α ≤ 1` and `2vα ≤ κ(1−α)`, then `α` does no better than pro rata. With `rs_beats_pro_rata`, the sign of `rs(α) − rs(1)` is the sign of `(1−α)(2vα − κ(1−α))`. So once `v > 0`, pro rata is never optimal.
- `rs_example`: with `θ = κ = 1`, `v = 4` and `n = 2`, equal split gives 3/16 against 1/10 under pro rata. This reverses stage 460's ranking.
- `discounted_total`, `discounted_rank`: with discount `β ∈ [0, 1)` and the same surplus `s` every period, the discounted total is `s/(1−β)`. Any strict one-period ranking of rules therefore carries over to the infinite horizon.

Whether pro rata maximises output depends on how much risk contributors bear. With risk-neutral contributors it does (460); with any risk aversion, partial risk sharing does better. How large `v` is in practice is an empirical question.

## Open
- The infinite horizon with feedback, where rules change holdings and holdings change later contributions.
