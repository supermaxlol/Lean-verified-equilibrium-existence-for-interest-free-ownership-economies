# The vote on new compute can end in two ways

Module: `CoreTwoAnswers.lean`. Label: **NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

## NEGATIVE

- `two_answers_NEGATIVE`: one economy of the core, cut to two dates, has two vote equilibria. In one nothing is invested in new compute. In the other the
  whole rent of compute is. Everybody eats strictly more, at both dates, in the one where nothing is invested.

## The economy

One owner who does not work, and two alike workers, with one vote each. So the two workers decide. They hold 0.2% of all claims each at the start, and the
owner holds the rest. No levy, no risk, financing open. Compute is short at both dates. The rent of compute is paid to claims, and new compute is paid from the rent.

## Why

The workers vote and the owner pays for nearly all of it. When more is invested, the owner has less and carries less capital on. Then pay at the second
date is lower, and a worker who eats less values an addition to it more. So the workers vote for more. Each choice makes the other one right.

## Proved on the way

- `best_two`: when a plan on two dates is best.
- `is_answer`: an outcome of this economy, from six conditions on numbers.
- `D2_base`: the economy meets the core's conditions (`VoteBase`).
- `base0`, `top0`: the floor on compute asks for nothing (it is one half, and one unit is left), and the whole rent can be spent on compute. So a share of one means the whole rent.

## Limits

- **Two dates.** `CoreTwoAnswersForever` has two outcomes with no last date, for other economies: compute is dear there, and what people eat is not compared.
- The numbers are not yearly. The workers' patience is `0.035` and the owner's is `0.5`. Compute loses most of itself between the dates.
- Voters take capital and returns as given, as everywhere in the core (`yInv`). A worker does not count what its vote does to the owner's saving.
- The comparison is between two outcomes. It is not a proposal that anybody can vote on: at each outcome, no group that can carry a change gains from one.
- Not every case has two. When one path of compute is given, `CoreForgetsStart.one_outcome_with_closures` and `CoreOneWhenUnlike` have one outcome under their conditions.
