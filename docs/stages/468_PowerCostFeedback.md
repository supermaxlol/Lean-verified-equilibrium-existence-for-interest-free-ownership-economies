# Stage 468: non-quadratic (power) contribution costs in the holdings-feedback dynamic

Status: PROVED

File: [`formal/PowerCostFeedback.lean`](../../formal/PowerCostFeedback.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 10 clean audits, no sorryAx). Helper lemmas (`x_pos`, `xN`, `x_mono`, `pstep_pos`, `pos_iter`) are covered transitively by the audited theorems.

## Setup
Contribution cost is `κ c^p / p` with `p > 1`. The quadratic case of stages 462–466 is `p = 2`. In stage 462's pure pro-rata dynamic, household `i` keeps fraction `x_i` of the output `θc` it creates.

## Results
- `power_best`: a contributor who values a unit of contribution at `w > 0` maximises `w c − κ c^p / p` over `c ≥ 0` at `c* = (w/κ)^(1/(p−1))`. The proof uses Bernoulli's inequality, not calculus.
- The induced dynamic is `u_i' = u_i + (b x_i)^r`, with `b = θ/κ` and `r = 1/(p−1)`.
- `order_step`, `order_iter`: holdings stay positive and their ranking is preserved for every `r ≥ 0`.
- `ratio_step_le`, `ratio_antitone`: if `r ≤ 1` (`p ≥ 2`, costs at least as convex as quadratic), the ratio of a larger to a smaller holding never rises.
- `ratio_step_ge`, `ratio_monotone`: if `r ≥ 1` (`1 < p ≤ 2`, costs flatter than quadratic), that ratio never falls.
- `p_two_iff`: `r ≤ 1 ↔ p ≥ 2`. At `p = 2` both directions hold, so ratios are frozen, as in stage 462.

## Reading
The quadratic case is the knife edge. Steeper cost curvature makes contributions grow less than proportionally with holdings, which equalises. Flatter curvature makes them grow more than proportionally, which concentrates. Whether ownership concentrates under pro-rata payouts therefore depends on the shape of contribution costs, an empirical question this model does not answer.

## Open
- Strict monotonicity and limits of the ratio.
- Cost families other than power costs.
- Power costs combined with mixed payout rules (`lam > 0`) and risk aversion.

Four tests: `ratio_antitone_witness` applies `ratio_antitone` and `p_two_iff` at `b=1`, `r=1/2`, holdings `(1,3)`: the ratio does not rise above `3`. `ratio_antitone_NEGATIVE` keeps `b` and the holdings and drops the named hypothesis `hr1` (`r ≤ 1`) at `r=2`, where the ratio rises to `57/17`. Composition: `r = 1` is stage 462's quadratic case with frozen ratios. Hollow: initial and negative ratios `3` and `57/17` are computed.
