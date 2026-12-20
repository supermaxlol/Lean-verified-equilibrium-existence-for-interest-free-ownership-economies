# Stage 926: SpendDownOneExists (when the one-date spend-down applies)

Status: PROVED

File: [`formal/SpendDownOneExists.lean`](../../formal/SpendDownOneExists.lean) (4 audited declarations; imports Mathlib, `SpendDownOne`). Status: **compiled** for the original declarations (0 errors, 0 warnings, standard axioms only, no sorryAx); the backfill witness and NEGATIVE below are added but not yet compiled.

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

Backfill (not yet compiled): `witness_spend_down_exists` applies `spend_down_exists` at `β = 1 / 2`, `R = 1`, `W0 = 3`, `y = 1` against the zero-saving plan; `spend_down_exists_NEGATIVE` drops the named hypothesis `hcap` at `β = R = y = 1`, `W0 = 3`, where the spreading plan with flat consumption `5 / 3` beats the one-date plan over three dates.

## Not claimed

That the intervals for all lengths `n` cover every starting wealth.
