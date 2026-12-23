# Which way the vote on new compute capacity goes

Module: `CompleteLoopVoteInvest.lean`. Label: **PARTIAL**, proved one date before the last. Author: Shehzad Ahmed.

People vote on how much of the compute rent goes into new capacity. This note says where that vote ends up.

| Result | Content |
| --- | --- |
| `more_compute` | Up to demand, added capacity adds more output than it costs to run. |
| `invest_all` | A decisive coalition that brings no claims in, and gains at every next node, gets the whole useful investment. |
| `save_by_labour` | Before a last date, a household that brings no claims in saves, for its labour, no more than any other. |
| `invest_before_last` | So a decisive coalition without claims gets the whole useful investment one date before the last. |
| `invest_witness` | Yearly numbers, one vote for each person, the reserve levy and two dates. Compute earns a rent, and either all of it is invested or the scarcity ends. |

**NEGATIVE.** `claims_rule_NEGATIVE`: if votes go by claims, people without claims are never decisive.

**Remaining gaps.**

- Dates further from the end are open. There the coalition holds claims of its own.
- What owners choose when they decide is open.
- Hours are fixed. Households share the same patience and curvature.
- That the coalition is decisive is assumed. One vote for each person makes it so in the witness.
