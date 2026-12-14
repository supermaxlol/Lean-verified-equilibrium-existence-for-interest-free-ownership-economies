# Stage 926: SpendDownOneExists (when the one-date spend-down applies)

Status: PROVED

File: [`formal/SpendDownOneExists.lean`](../../formal/SpendDownOneExists.lean) (2 audited declarations; imports Mathlib, `SpendDownOne`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 915 proved the one-date plan optimal under conditions on the saving `s`. Here the
conditions are stated in terms of starting wealth alone, with `s` given by Stage 915's formula
`s = (β R W0 - y) / (R (1 + β))`.

* `first_cons`: the plan's first consumption is `(R W0 + y) / (R (1 + β))`, always positive.
* `spend_down_exists`: if `y ≤ β R W0` (wealth is large enough to save) and
  `(β R)^2 (R W0 + y) ≤ y R (1 + β)` (not so large that saving for two dates is better), the
  one-date plan with that `s` is optimal among all no-borrowing plans at every horizon.

So for a whole interval of starting wealth the optimal no-borrowing plan is known in closed form.
Below the interval the household consumes its wealth and then its grant (Stage 907). Above it,
Stage 920 covers longer plans.

## Not claimed

That the intervals for all lengths `n` cover every starting wealth.
