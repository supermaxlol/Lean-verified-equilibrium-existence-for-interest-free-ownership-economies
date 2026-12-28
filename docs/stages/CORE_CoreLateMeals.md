# Late meals are worth little, for all curvatures near one at once

Module: `CoreLateMeals.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

What `CoreAnyCurvature` needs from one household, at given returns and incomes. Nothing here mentions votes or capital.

## PROVED

- `uAny`, `uAny_support`: one utility for every curvature, `log` at one. A unit eaten is worth `c ^ (-σ)`, also at one.
- `small_move`: at a best plan with curvature above one, a small move towards any rival plan before date `N` gains at most what the best plan's meals from date `N` on are worth.
- `late_small`: what is eaten from date `N` on is worth at most `τ N`, and `τ N` goes to zero. One `τ` serves every curvature above one and up to a given one, all returns and
  incomes in the bounds, and all best plans.
- `owner_tail`: the step for somebody with no pay. What they eat from a date on is worth at most a fixed multiple of what they eat at that date.
- `meal_floor`: a floor under each meal that doesn't depend on the curvature.
- `best_limit`: best plans at curvatures that go to `σ` from above one lead to a best plan at `σ`, also when `σ` is one.

## Limits

- Curvature below one is not covered: `small_move` uses that a smaller meal has a larger weight `c ^ (1 - σ)`.
- Somebody has pay at every node, or no pay at any node (`PaidOr`).
- `τ` has no size given.
