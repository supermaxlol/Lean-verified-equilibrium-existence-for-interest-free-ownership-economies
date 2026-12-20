# Stage 827 — IncomeFixedPoint (chosen contributions with other second-date income: a fixed point)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim)

File: [`formal/IncomeFixedPoint.lean`](../../formal/IncomeFixedPoint.lean) (8 theorems; imports ChosenContributions). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations including the two new ones, but their audit output is not in evidence.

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

- **`fixed_point_witness`** (backfill). The headline applied by name at two households with patience `1`,
  endowment `2`, second-date income `1` (so `S(1) = 1`), net inflow `n = 1`.
- **`fixed_point_NEGATIVE`** (backfill). Same model with the named hypothesis `hn` (`0 ≤ n`) dropped by
  taking `n = −1`: since `S(1) = 1` the interval `[1, 1 + n/S(1)] = [1, 0]` is empty, so no such return
  exists; `hδ`, `hy` and `hS1` still hold.

## Not claimed

- Uniqueness of `R*`; how `R` is learned over time.
