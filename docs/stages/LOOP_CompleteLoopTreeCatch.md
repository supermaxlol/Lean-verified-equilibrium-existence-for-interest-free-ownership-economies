# Best plans on cuts converge to a best plan with no last date

Module: `CompleteLoopTreeCatch.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

| Result | Content |
| --- | --- |
| `catch_limit` | A best plan on every cut, with plans, returns and incomes that converge node by node, and a safe plan whose value adds up over the whole tree. Then the limit plan keeps the limits, consumes a positive amount at every node, and catches up with every such plan. |

It replaces the income floor of `CompleteLoopTreeFamily`, so a household may own and never work. It is applied
in `CompleteLoopVoteTreeCut.limit_core`, where `safe_plan` gives the safe plan for a worker and for an owner.
The witnesses are `owner_no_last_date_witness` and `CompleteLoopVoteTreeJoin.owner_risk_witness`.

Limits. Curvature is above one, and financing is open or closed at each node.
