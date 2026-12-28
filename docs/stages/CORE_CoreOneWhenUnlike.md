# One outcome when people differ

Module: `CoreOneWhenUnlike.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopOneOutcome` and `CoreForgetsStart` prove one outcome when everybody is in proportion: one patience, one curvature, and claims in
proportion to labour. Here people differ. Some own and some work, or claims are divided in any way.

## PROVED

- `one_outcome_owners_workers`, the main result. Real risk, votes, and cuts that shut financing. The owners are in proportion among themselves.
  Everybody else starts with no claims and is impatient enough: patience, times the highest return, times (highest pay over lowest pay) to the power
  of curvature, is below one. Then two outcomes in one band of capital, with the same split of the levy and the same path of compute, are the same
  outcome. Claims, capital and what everybody eats agree at every node, and the workers never save. The conditions on people and technology are
  all on what is given.
- `never_saves`, `Givens.workers_never_save`: the reason the workers hold nothing. It is derived, not assumed.
- `one_outcome_savers`: the same when it is only known that nobody but the savers carries claims.
- `exactly_one`: one owner who also works, workers, compute that is never short and does not wear out, and a fixed split. There is a floor
  under capital that does not depend on how patient the workers are. If they meet the condition at that floor, an outcome above it **exists** and is
  the **only** one.
- `one_outcome_any_division`: a certain future, open financing, one patience and one curvature, and any division of claims and labour. Of the outcomes
  in which **everybody holds claims at every date**, there is at most one for each split and path of compute in a band.
- `owner_worker_witness`, `any_division_witness`: examples that meet every condition, and the outcome itself. The numbers are yearly, except the
  worker's patience in the first, which is some number above zero.

## How

`one_path` compares two paths of capital by one saver's worth of a claim. If one path has less capital at some date, that gap can only grow, and it
passes every bound. `side_of_holder` gives that saver when owners save, and `side_of_all` when all hold claims. Workers who never save are compared
with the plan of never saving, over all dates at once (`carried_loss`), so nothing is assumed about the date at which they would stop.

## Limits

- "Everybody holds claims at every date" is asked of **both** outcomes in `one_outcome_any_division`. A second outcome in which somebody runs out of
  claims is **not** ruled out.
- The split of the levy and the path of compute are the same in both outcomes by hypothesis. Different splits give different outcomes
  (`CompleteLoopOneOutcome`). In `exactly_one` both follow from the givens.
- `exactly_one` counts the outcomes that keep capital above the floor. The floor comes from the existence proof and has no formula here. An outcome
  that falls below it is not ruled out.
- The condition on the workers is enough, not needed. In the witness their patience is some number above zero, and it can be very small.
- The return has to fall fast enough with capital, as in `CoreForgetsStart`.

## OPEN

- Real risk where some people hold claims at some nodes and none at others, as patient workers do who save against bad years.
- Whether people who differ can give two outcomes **with the same path of compute**. No example is known here. When the vote settles the path they can (`CoreTwoAnswersForever`).
