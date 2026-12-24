# CRRA households when discounts are summable

Module: `CompleteLoopCRRASummable.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `PathHyp.toSum`: the old condition of `CompleteLoopCRRADated.PathHyp`, every
  one-date factor `β R_{t+1}^{1-σ}` below one bound `k < 1`, implies the weaker
  `SumHyp`.
- `step_bellman_any`: the one-date CRRA optimum at any positive return and
  patience, with no bound on `β R^{1-σ}`.
- `SumHyp.bellman`: the dated CRRA optimum on the path, under `SumHyp`.
- `plan_optimal_sum`: the closed-form plan beats every feasible plan over any
  horizon up to a tail.
- `tail_tendsto_sum`: the tail vanishes, because it is the tail of the summable
  series that defines the coefficient `z`.
- `summable_without_bound` (non-vacuity): a return path that breaks the
  one-date bound at its first date and meets `SumHyp`.

## What is assumed

- `SumHyp`: curvature `σ` is positive and not one, patience `β` is positive,
  every return `R t` is positive, and the products of the discounted factors
  over blocks of dates are summable at every date.
- For `plan_optimal_sum`, the closed-form plan's wealth path is positive, grows
  by the stated saving rule, meets its budget, and the rival plan is feasible
  with positive consumption before the horizon.

## What fails

- No NEGATIVE in this file.

## Where it stops

- The header states no further limits. The results are the dated CRRA results
  of `CompleteLoopCRRADated` and `CompleteLoopOneChain` restated under
  `SumHyp`; ordinary yearly numbers with curvature two or three break the old
  one-date bound while the household's problem is still well posed.
- `plan_optimal_sum` compares plans over a finite horizon up to the tail term;
  the tail itself is handled by `tail_tendsto_sum`.
