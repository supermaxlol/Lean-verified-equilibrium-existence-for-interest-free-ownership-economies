# Who is above stays above

Module: `CoreAboveStays.lean`. Label: **PARTIAL**, with the limits named below. Author: Shehzad Ahmed.

`CoreFirstCharter` needs owners who never work and workers who never save. Here everybody works, everybody may save, and all have the same patience.

## PROVED

- `above_stays`: two classes. The upper class starts with more claims for each unit of work. Then at every node everybody in it holds a larger part of all claims than of all work, and everybody else a
  smaller one. Real shocks, closures that shut financing, and the limit of no debt.
- `first_charter_working`, the main result. The upper class does at least half of the work and is less than half of the heads. Under votes by claims every vote leaves the levy on work, at every node, in every
  outcome that keeps the accounts. Under votes by heads every vote puts it on claims. The people, the technology, the shocks and the first claims are the same.
  An outcome that keeps the accounts (`Kept`) is a vote equilibrium with the core's node links. The core shows those links once an equilibrium stays in a band. Here they are part of the claim.
- `all_work_witness`: yearly numbers throughout, patience `0.94`. One household does 60% of the work and starts with 90% of all claims. Two do 20% each and start with 5% each.
- `order_kept`, `step_strict`: of two people, whoever has more claims for each unit of work keeps more.
- `left_is_worth`: whoever could carry one more claim expects at most a unit from it.

## How

If two people crossed at a node, let both take the mean of their two plans from there on, for each unit of work. Both can. Together they gain, because the two meals at that node come closer. So one of
them had a better plan.

## Limits

- **PARTIAL for the voting rule itself.** These are the votes on the split, one at each node, as in the core. Whether a group would also hold on to its own *rule* against a whole path of later splits is not
  shown. `CoreSellFirst.replan_NEGATIVE` shows that it fails when the group holds only a little more than its part of the work. `CoreGapHolds` has a gap that is enough, and `CoreBothKeep` has both charters at rest, each keeping its own rule.
- One patience and one curvature for all, and exactly two classes. With three classes the middle one may cross its part of the work. Not shown either way.
- The vote on new compute is not looked at. The two charters may differ there too.
- The result compares who pays the levy under the two charters. It does not compare how much each class owns under them.
- The result says who is above, not how far. It does not say that the gap grows (`CoreShareFormula`).
- The charter is given. Who writes it is not modelled.
