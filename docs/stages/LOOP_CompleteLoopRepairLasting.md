# Cost jumps that last, with a reserve, and no last date

Module: `CompleteLoopRepairLasting.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

The theorem to cite is `lasting_no_last_date`. Along every history the cost of administration jumps for good at most `N` times, and
each jump doubles it. Jumps that pass may come at every date, each at most the reserve `R`. The levy refills the stock to one
administration at the cost in force and `R`. Then there is a vote equilibrium with no last date in which the whole chain holds at
every node and every use of output is named. Extra bills and administration are paid in full.

What the reserve buys: `lasting_open_iff`. On the date of a lasting jump financing stays open exactly when the reserve covers the
extra bill and two administrations at the old cost. `both_row` bounds failures in a row by the lasting jumps so far and one more.

By hand, at the numbers of `lasting_witness`: administration costs 100 and the reserve is 100. A jump that lasts needs
`2 * 100 = 200` from the reserve to leave financing open, so it closes for that date. The highest cost is `4 * 100 = 400`, the
highest levy is `8 * 100 + 100 = 900` units, and at `1 / 100000` of output each that is 0.9% of output.

Witnesses: `lasting_witness` has a cut, a passing jump and a lasting jump at chance `1/8` each after every history.
`lasting_owner_witness` adds chosen hours and an owner who never works.

NEGATIVE: `fixed_jump_NEGATIVE`. When every state may follow every history, a state that always brings a lasting jump brings any number
of them. So the bound `N` can hold with real jumps only when what a state brings depends on the history. With no bound at all the
levy passes all of output (`CompleteLoopRepairSurge.endless_surge_NEGATIVE`).

Limits: the number of lasting jumps along a history is bounded and each doubles the cost. No extra bill comes on the date of a cut.
The levy's size is a rule, not a vote. Uniqueness is not claimed. The full list is in the file.
