# Saving at the margin in the complete core, with risk and no last date

Module: `CoreMargins.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

The complete core (`CompleteLoopVoteTreeJoin.complete_no_last_date`) says that
each household's plan is best. The older joint theorems asked for conditions at
the margin instead, and took them as given: marginal values at every date, and
claims that fade in value. Here they are proved for the core's own plans.

## Results

- `saving_up` (**PROVED**): where a household may carry more, a unit consumed
  now is worth at least what the unit returns at the next nodes, valued there.
  This covers corners: a household that carries nothing.
- `saving_down` (**PROVED**): where it carries claims and no next node holds it
  to the limit of a closed node, the two are equal together with `saving_up`.
- `claims_fade` (**PROVED**): claims carried out at date `t`, valued at
  marginal utility and added over all histories, tend to zero. The household
  needs one plan of finite value.
- `core_margins` (**PROVED**): all three at every vote equilibrium of the core
  in its band, for every household.

## NEGATIVE

- `corner_NEGATIVE`: drop the condition that the household carries claims. The
  equality fails.

## Limits

- At a closed node, and at a node whose next node is closed and holds the
  household to its limit, only one side is proved.
- Curvature is above one, as in the core.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1758 R5 and 1781 R5: the conditions at the margin with risk and no last date, corners, and claims that fade.
- 1665, 1716 and 1728: marginal values that were given.

The older statements and their labels are unchanged. This result stands beside them.
