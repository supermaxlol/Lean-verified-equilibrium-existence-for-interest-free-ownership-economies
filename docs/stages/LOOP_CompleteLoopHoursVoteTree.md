# Votes on a levy that changes how much people work, on every finite tree

Module: `CompleteLoopHoursVoteTree.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

**Cite `split_votes_on_every_tree`.** Labour's part of the levy is a levy on wages. When a vote moves it, hours,
output and compute rent move too, and a voter reads them at each split it compares.

| Result | Content |
| --- | --- |
| `heldT_exists`, `rangeT`, `sim_votes` | Existence and the range of capital, at a technology that is the economy's own while compute is scarce. |
| `scarce_all` | Compute is scarce at every node of such an equilibrium. |
| `split_votes_on_every_tree` | So the equilibrium is one of the economy itself. No range and no scarcity is assumed. |

**Limits.** The tree is finite. At least one household can work, and one that never works has some claims at the start. Compute is scarce at the start and wears out fast enough.
Nobody may build more compute than next date's demand under the heaviest levy on wages. A voter on the split takes
the investment at that node as given. The levy's size is given. Uniqueness is not claimed.

The complete loop on top of it, with its witness, accounts and NEGATIVE, is `CompleteLoopHoursVoteTight`.
