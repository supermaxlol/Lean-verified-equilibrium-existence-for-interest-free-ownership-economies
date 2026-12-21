# Stage 451: discounted expected household welfare over many dates

Status: PROVED

File: [`formal/DiscountedWelfare.lean`](../../formal/DiscountedWelfare.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 3 clean audits).

## Setup
- Any probability law on outcome paths over `T` dates: i.i.d. (445), Markov (449) or any other.
- On each path, at each date, a distribution rule pays out the total.
- Discounted welfare is `Σ_t β^t Σ_i u(b + d)`, with `u` concave.

## Results
- `discounted_bound`: expected discounted welfare under any full-payout rule is at most the expected discounted equal-split bound.
- `discounted_attains`: a rule that equalizes final resources at every date on every path attains that bound.
- `discounted_bounded`: if utility values are at most `M ≥ 0` and the discount factor `β < 1`, expected discounted welfare is at most `n M / (1 − β)` for every horizon `T`, so the infinite-horizon value is bounded.

## Limits
- Which social welfare function to use is a normative choice.
- Resources are given per path and date. Rules that change future resources through reinvestment are not compared here.

Four tests: `discounted_bound_witness` applies `discounted_bound` to one path, two households, two dates, discount `1/2`, utility `-x^2` and payout `(4,0)` each date; discounted welfare `-24` is strictly below the bound `-12`. `discounted_bound_NEGATIVE` keeps that model and drops the named hypothesis `hu` (concavity): with utility `x^2` welfare `24` exceeds the bound `12`. Composition: the bound is stage 432's `rule_bound` applied date by date and path by path. Hollow: both sides are computed to distinct numbers, so the inequality is not a restated hypothesis.
