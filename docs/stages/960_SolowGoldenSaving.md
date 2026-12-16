# Stage 960: SolowGoldenSaving (the saving share that maximises rest consumption)

Status: PROVED

File: [`formal/SolowGoldenSaving.lean`](../../formal/SolowGoldenSaving.lean) (3 audited declarations; imports Mathlib, `SolowStep`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

At the rest stock `K_s` of Stage 951, consumption is `c(s) = (1 - s) A K_s^α`.

* `log_cons`: `log c(s) = log(1 - s) + log A + α/(1-α) · log(s A / δ)`.
* `golden_share`: for every share `0 < s < 1`, `c(s) ≤ c(α)`. Investing the capital share `α`
  gives the most consumption at rest.
* `optimal_share_below`: the optimal path of Stage 945 invests `αβ < α`, so it does not maximise
  rest consumption. Patience below one makes waiting costly.

## Not claimed

Anything about welfare along the path to the rest stock.
