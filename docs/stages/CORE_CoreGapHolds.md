# Far enough above to keep the rule

Module: `CoreGapHolds.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`CoreSellFirst.replan_NEGATIVE` shows that a group which holds a little more than its part of the work can lose its own rule. Its members gain when they sell first and the levy falls on claims after.
This file gives a gap that is enough.

## PROVED

- `firm_no_gain`: a household that always holds more than its part of the work, and is **firm**, gains from no path of splits, at no node, however it plans its claims anew. Shocks, closures and the limit
  of no debt are in.
- `firm_keeps`: a group of such households that is decisive at every node keeps the levy on work, as far as the ballot allows, and keeps the rule. Every member has to be firm. Any other decisive group has a member
  in it, because the quota is at least a half. Nothing is asked of the others.
- `firm_of_one`: one number for all nodes is enough to be firm.
- `gap_witness`: one economy at yearly numbers, with a levy of 1% and two households that do half of the work each. The first keeps the rule when it holds from 70% to all of the claims. It does **not** keep it when it holds from
  50% to 50.002%. Its part stays the same at every date. At 100% the other household holds nothing.

## What firm says

The **margin** is what a household eats above its part of the work of what all eat. The **bite** is the most that the levy can take from a claim. Firm asks at each node that the margin, times a number that curvature and the return
set, covers the bite. At rest the margin is the gap in claims times the return beyond wear and capital. So at rest, for a small levy, the formula asks for a gap in proportion to the levy. That is read off the formula, and no
theorem states it.

## How

- A plan gains from the levy on claims only while it holds **less** than the part of the work. Let `y` be how far it is below. The gain at a node is at most the bite times `y`.
- An account runs along the tree, in `y` squared. What goes out below on one node is owed at the next nodes, weighed by what a unit is worth to the household itself. So a gain long after a sale is set against what the household
  eats less at that same node.
- Whoever stays below has less and eats less, and `less_costs` bounds that cost for a fall of any size. `node_pays` is the one inequality at a node. Where `y` is zero it is trivial.
- The account starts at zero, because the household holds more than its part at the start. It ends at zero, because `held_fades` bounds what is held in the end.
- At a shut node the price of an old claim is the household's **own** (`claimPrice`), so a sale there loses what the price is above one.

## Limits

- Prices, capital, capacity and investment are given to the voter, as in `CoreRuleKeepsItself`. What a rule does to the vote on new compute is not counted. Labour is as in the plain core.
- Firm is a condition on the outcome in force, node by node. It is shown here for an economy at rest. With shocks it may fail. It needs a return above one after the bite, at least on the mean of the nodes. The weights may
  differ by node, so one bad year need not break it, but no example with shocks is given.
- The witness is at rest, without shocks or closures.
- Enough is not needed. `CoreBothKeep.two_thirds_keep` brings the 70% down to 67%. Between 50.002% and 67% the witness economy is **OPEN** in Lean. Numbers, not proved, put the true line near 65%, and at 60% the household still gains from selling first.
