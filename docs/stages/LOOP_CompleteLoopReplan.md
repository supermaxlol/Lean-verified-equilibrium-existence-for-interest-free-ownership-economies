# Planning again after a shock nobody forecast

Module: `CompleteLoopReplan.lean`. Label: **PROVED**, with the gaps named below. Author: Shehzad Ahmed.

After a bill that was on nobody's list, households plan again from the capital, compute capacity, claims
and stock that are there. The floors under capital and capacity are chosen once and do not fall.

| Result | Content |
| --- | --- |
| `after_surprise` | A surprise that fits in the reserve leaves people at a start inside the same band. The date settles with the surprise as its own use, paid in full. |
| `replan` | After any number of surprises that fit, an equilibrium with votes exists from there on every finite tree of shocks, new ones included. |
| `replan_witness` | Yearly numbers, any number of surprises that each double a date's cost of administration. |

The range comes from `votes_from_every_start` in `CompleteLoopVoteTreeRange` and `family_range_from` in
`CompleteLoopNodeRange`: one band serves every start inside it at which financing is open.

**NEGATIVE.** `too_big_NEGATIVE`: one unit more than the reserve leaves no start to plan from.

**Remaining gaps.**

- The size of a surprise is assumed, and it does not fall on the date of a cut. A larger one closes
  financing.
- A surprise is a bill. It does not destroy capital, claims or compute.
- Nobody is said to have done well against it. Each tree is finite.
