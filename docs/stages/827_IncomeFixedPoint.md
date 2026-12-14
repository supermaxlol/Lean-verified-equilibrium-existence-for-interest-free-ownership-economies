# Stage 827 — IncomeFixedPoint (chosen contributions with other second-date income: a fixed point)

Status: PROVED

File: [`formal/IncomeFixedPoint.lean`](../../formal/IncomeFixedPoint.lean) (6 theorems; imports ChosenContributions). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 6 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

819 assumed no second-date income besides the fund, so contributions did not depend on the return. Here household `h`
also receives `y_h > 0` later: utility `log (w_h − τ) + δ_h log (y_h + R τ)`.

## Proved

- **(i) `ts_mem`, `optimal_y`.** At return `R > 0` the best contribution is
  `τ_h(R) = max 0 ((δ_h w_h R − y_h)/(R(1 + δ_h)))`, at least as good as every `τ ∈ [0, w_h)`.
- **(ii) `tau_mono`, `S_mono`, `S_cont`.** Contributions rise with `R`; their total is monotone and continuous.
- **(iii) `fixed_point`.** With expected net productive inflow `n ≥ 0` and positive total contribution at `R = 1`,
  there is `R* ∈ [1, 1 + n/S(1)]` with `(R* − 1) S(R*) = n`: the return members expect, given which they choose
  their contributions, is the return the fund pays under fair shares. This is a rational-expectations equilibrium of
  the contribution stage.

## Not claimed

- Uniqueness of `R*`; how `R` is learned over time.
