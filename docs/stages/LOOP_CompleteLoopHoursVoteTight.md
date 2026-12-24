# The complete loop in which the vote on the levy moves hours

Module: `CompleteLoopHoursVoteTight.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

**Cite `split_votes_tight`.** On every finite tree of shocks there is one equilibrium in which households choose
consumption, hours and claims, vote at every node on who pays the levy and on new compute, the milestone chain holds,
and every use of output is named. The vote changes hours, output, rent and incomes.

| Result | Content |
| --- | --- |
| `split_votes_tight` | Existence from primitives, with the levy rule and the institution of `CompleteLoopVoteTight`. |
| `split_at` | The accounts of a node: the labour market clears at the levy on wages in force, all compute is used, budgets hold, and goods balance with the cost of work named. |
| `SplitAt.moves` | Moving the levy off wages raises output, and the hours of every household that can work, at the capital and compute of that node. |
| `SplitSettle`, `SplitLast` | Settlement with administration, the stock carried on and what a cut destroyed as terms of their own, and settlement at a last date. |
| `best_hours` | No other plan of consumption, hours and claims does better. |
| `split_witness` | Yearly numbers. Capital loses 8% a year and compute a third. The levy is 1% of output, and 2% after a failed repair. A closed node with a next date is on the tree. |

**NEGATIVE.** `no_wear_NEGATIVE`: drop only the condition that compute wears out. Capital falls after a failed repair,
compute does not, and in every vote equilibrium compute is more than is demanded at the second date. Whether a vote
equilibrium exists there is not claimed. `CompleteLoopHoursScarce.owner_jumps_NEGATIVE` says why scarcity matters: an
owner's best split can jump without it.

**Limits, in full.** The header of the module has the same list.

- The tree is finite. `CompleteLoopHoursVoteJoin.hours_loop` has no last date. Here, at the last date the institution's stock and the compute are still there.
- At least one household can work. One that never works has some claims at the start.
- Compute is scarce at the start and wears out fast enough. Nobody may build more of it than next date's demand under
  the heaviest levy on wages.
- Which split wins is not computed, and that the vote changes over time is not shown.
- The levy's size is a rule, not a vote. The cost of a unit of administration, the range of the split, the voting rule
  and its quota are given.
- A voter on the split takes the investment at that node as given. A voter on investment looks at that node and the
  next ones. Both take what others carry as given.
- A surge in costs is left out.
- Households do not work less when they are richer. All have the same response of hours to pay.
- Curvature is above one, patience below one, and depreciation between zero and one. Nobody borrows.
- The first capital, claims, compute and stock are given. Uniqueness is not claimed. The numbers are not fitted.
