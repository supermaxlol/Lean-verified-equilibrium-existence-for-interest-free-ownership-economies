# Two first charters that keep themselves

Module: `CoreBothKeep.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`CoreFirstCharter` has a first rule that keeps itself for good, for owners who never work and workers who never save. Here everybody works and may save. An economy at rest, with financing open.

## PROVED

- `both_charters_keep`, the main result. Three households at yearly numbers, with the same people, technology, patience, work and first **parts** of all claims. In a town that votes by claims, the levy falls on work at every
  node and the rule keeps itself. In a town that votes by heads, the levy falls on claims at every node and the rule keeps itself.
- `below_no_gain`: whoever holds less than its part of the work gains from no path that moves the levy to work, however it plans its claims anew. It may hold nothing.
- `above_no_gain`: the other direction. It is sharper than `CoreGapHolds.firm_no_gain`, but only at rest.
- `two_thirds_keep`: in the economy of `CoreGapHolds.gap_witness`, 67% of all claims is enough for half of the work, in place of 70%.
- `node_above`, `node_below`: the one inequality at a node, in each direction. `account_closes`: what they add up to.

## The conditions

Let `G` be the gap in claims, `ρ` the return beyond wear and capital, `e` the meal, `σ` the curvature, and `b` the most that a claim gains or loses at a node when the levy moves.

- Below: `b e ≤ σ ρ² G`. One inequality, with no small number in it. It uses that the curvature is at least one (Bernoulli).
- Above: one inequality too, asked for a plan that has sold everything.

Both are enough. Neither is shown to be needed.

## How

A voter below its part of the work gains from a levy moved to work only once it holds **more** than that part. It has to buy its way up first. Let `y` be how far a plan is above. The account of `CoreGapHolds` runs in the loss
that curvature takes from eating `ρ y` more, not in a square, because `y` has no top. At the far end the account is at most what the plan still holds, and that is what the household gave up for it.

## Limits

- **The two towns do not have the same amount of capital.** Each is where it rests. The levy on claims lowers what a claim gives, so the town that votes by heads has less. This compares two towns at rest. It is not one town that
  chooses its first rule, and it does not show what happens on the way after a change of the rule.
- **The majority eats less at rest under its own rule than in the other town.** Voters take prices and capital as given, so they don't count this. The levy on claims lowers capital, and wages fall with it. So the theorem says who keeps
  the rule, not that anybody is better off with it. `CoreLockCost` has the meals.
- No shocks and no closures. Prices, capital, capacity and investment are given to the voter, as in `CoreRuleKeepsItself`. The vote on new compute is not counted.
- Everybody's part of all claims stays what it was, in both towns. So the first rule decides who bears the levy and how much there is, not who owns which part.
- In the economy of `two_thirds_keep`, between 50.002% and 67% is **OPEN**.
