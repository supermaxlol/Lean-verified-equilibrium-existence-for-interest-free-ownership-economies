# A plan for the rules that later voters open again

Module: `CoreBrokenPromise.lean`. Label: **NEGATIVE**, by an exact example in the core. Author: Shehzad Ahmed.

`CompleteLoopRulePath.plan_stands` lets people vote once, before the first date, on a plan for the rules. The plan is then kept. Here the question is
whether later voters would open it again. They see the equilibrium of the plan itself, and vote on the split of the levy at their own date.

The plans on the table are promises. Until date `t` the ballot on who bears the levy is open. From date `t` on it holds one split only, and each plan names
a different one.

## NEGATIVE

- `promise_broken_NEGATIVE`: the vote is carried by households that never work. Some promise is beaten by no other in the first vote. Whichever it is, and
  whatever equilibrium follows, it is overturned at every node from date `t` on where there is a levy. Those who carry the vote there all gain
  from putting the least on claims.
- `promise_witness`: yearly numbers, two promises, from date 1 on.

So a vote held once is not enough to bind.

## PROVED on the way

- `gain_split`: who gains from another split at a node, also with data that differ by node.
- `idle_owns`: somebody who never works holds claims at every node.
- `open_kept`: a split left to the vote is not overturned.

## Limits

- A later vote changes one node's split and takes the later returns as given, as every vote in the core does. Whether voters who compare whole new
  equilibria would overturn the plan is **OPEN**.
- The households that carry the vote have their votes by the voting rule, whatever claims they hold. With votes by claims they would need more than the
  quota at the later date, which is not shown.
- The later vote is on the split of the levy, not on the voting rule. Whether the core brings a circle in votes on the rule stays **OPEN**.
- People here believe the promise when they save. What they do when they foresee that it will be overturned is not asked.
- A promise that puts the least on claims is not covered.
