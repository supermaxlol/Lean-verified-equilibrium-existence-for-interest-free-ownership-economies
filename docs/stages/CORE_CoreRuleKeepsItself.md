# A voting rule that keeps itself

Module: `CoreRuleKeepsItself.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

People vote on the split of the levy at every node, and on the voting rule too, again and again. A voting rule matters to people through the splits that
they expect it to bring. So a proposal for other rules is a proposal for another **path of splits**, from the node of the vote on. A rule **keeps
itself** when no coalition that is decisive under it gains from any such path, at any node. This holds for every belief about what another
rule would bring.

## PROVED

- `owners_keep`: if the rule in force always lets owners decide who never work, the levy falls on work as far as the ballot allows, and the rules
  keep themselves. Nothing is asked of anybody else's saving.
- `workers_keep`: if the rule in force always lets workers decide who start with nothing and do best never to save, the levy falls on claims as far
  as the ballot allows, and the rules keep themselves.
- `owner_no_gain`, `worker_no_gain`: the reason, for one person. The person may plan all claims anew under the other path, so it may sell
  before a levy falls on them.
- `idle_is_best`: when nobody would pay a unit for a claim, eating one's pay is the best plan. `Idles` is the condition, with a price for
  claims while financing is shut.

## How the pieces are used

- The vote on the split is the one in the core (`VInf.VoteEq`). `CoreBrokenPromise.gain_split` says who gains from a change of it at one node.
- Two decisive coalitions share a member (`VotingPower.quota_proper`), because the quota is at least a half.

## Limits

- People who gain are measured at the returns and the wages of the other path, given the capital in force. Capital under the other path is not
  solved for again. So this compares paths for one voter who takes prices as given, not whole new equilibria.
- The levy's size and the range of the ballot are the same under every path.
- A rule matters here **through the splits only**. Another voting rule would also change the vote on new compute. `withSplit` holds investment as in
  force, so that effect is not counted. Where nothing can be invested, as in the town of `CoreFirstCharter`, there is no such effect.
- Only owners who never work and workers who never save are covered. A worker who holds claims can sell them before the levy falls on them, and
  the test at one node does not settle that.
