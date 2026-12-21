# Stage 474: the limit of the power-cost holdings dynamic

Status: PROVED

File: [`formal/PowerCostLimit.lean`](../../formal/PowerCostLimit.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 9 clean audits, no sorryAx).

## Setup
Stage 468: with contribution cost `κc^p/p`, household `i` adds `(b x_i)^r` to its holdings each date (`b = θ/κ`, `r = 1/(p−1)`). For `r ≤ 1` (`p ≥ 2`) the larger-to-smaller ratio never rises. Open were strict monotonicity and the limit.

## Results
- `step_contract`: for `0 ≤ r ≤ 1`, with `ρ = u_j/u_i ≥ 1`, `ρ' − 1 ≤ (ρ − 1)(1 − (1−r)(b x_i)^r/(u_i + (b x_i)^r))` (Bernoulli: `ρ^r ≤ 1 + r(ρ−1)`).
- `strict_ratio_step`: for `r < 1` (`p > 2`) and `u_i < u_j` the ratio falls strictly.
- `sum_iter_le`: total holdings grow by at most `n b^r` per date.
- `share_lower`: every share stays at least `u_i/(n Σu)`.
- `ratio_tendsto_one`, `share_tendsto`: for `b > 0` and `0 ≤ r < 1`, every ratio tends to 1 and every share to `1/n` (using the contraction lemma of 473).

## Reading
Contribution costs steeper than quadratic equalise ownership under pure pro-rata payout. At `p = 2` ratios are frozen (462); for `1 < p < 2` stage 468 shows the ratio never falls, so ownership concentrates or stays put.

## Open
- The limit for `1 < p < 2` (`r > 1`) under pure pro-rata payout.
- Other cost families. (Power costs with `lam > 0`: stages 476 and 479.)

Four tests: `share_tendsto_witness` applies `share_tendsto` and `strict_ratio_step` at `b=1`, `r=1/2`, holdings `(1,3)`: household 0's share tends to `1/2` and the ratio falls strictly below `3` at once. `share_tendsto_NEGATIVE` keeps `b` and the holdings and drops the named hypothesis `hr1` (`r < 1`) at `r=1`: holdings grow by a common factor and the share stays at `1/4`. Composition: the harmonic contraction lemma is stage 473's `contract_tendsto`; `r=1` is stage 462's frozen-ratio case. Hollow: frozen share `1/4` and limit `1/2` are computed and distinct.
