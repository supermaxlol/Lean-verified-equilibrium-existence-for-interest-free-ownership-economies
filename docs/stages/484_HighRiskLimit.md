# Stage 484: risk aversion of any strength equalises ownership in the long run

Status: PROVED

File: [`formal/HighRiskLimit.lean`](../../formal/HighRiskLimit.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 7 clean audits, no sorryAx).

## Setup
This is the stage 467/473 holdings-feedback dynamic under pure pro-rata payout. Contributor `i` adds `θ x_i / (κ + v x_i²)` per date, where `x_i` is their share, `κ > 0` is the cost and `v > 0` is the risk penalty. Stage 473 proved convergence only for `v ≤ κ`. Its `order_reversal` example showed that for `v > κ` holdings can swap order, so the monotone argument fails.

## Results
- `pair_step`: let `ex = max(w_j/w_i, w_i/w_j) − 1`. Then one step gives `ex' ≤ max(ex·(1 − B), θ/(Nκ))`, where `B` is the stage-473 contraction factor and `N` is total holdings. When the order reverses, the overshoot is at most `θ/(Nκ)`.
- `sum_iter_ge`: total holdings grow by at least `θ/(κ+v)` per date.
- `ex_bound`, `share_lower`: inequality stays bounded, and every share stays above a fixed positive constant.
- `ex_tendsto`: `ex → 0`, using the stage-479 `max_contract_tendsto`.
- `ratio_tendsto_one`, `share_tendsto`: for every `θ, κ, v > 0`, every holdings ratio tends to 1 and every share tends to `1/n`.

## Reading
Large risk aversion can reorder holdings along the way, but it cannot stop convergence to equal shares. This removes the `v ≤ κ` restriction from stage 473.

## Open
- Rates of convergence.
- (Risk aversion with `lam > 0` is stage 479 `risk_share_tendsto`, any `v ≥ 0`.)
