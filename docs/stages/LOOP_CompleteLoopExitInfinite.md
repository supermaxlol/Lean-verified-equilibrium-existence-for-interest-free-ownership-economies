# The right to leave, with no last date

Module: `CompleteLoopExitInfinite.lean`. Label: **PROVED**, with NEGATIVEs. Author: Shehzad Ahmed.

| Result | Content |
| --- | --- |
| `exit_no_last_date` | Any levy rule with levies at most `lbar` and at most `k` closures in a row: in the complete equilibrium with no last date, any one household can stop holding claims at any node, consumes all its claims bring and its income there and its income afterwards, and a positive amount at every node if it has some labour. |
| `exit_witness` | The same on `risk_witness`, the yearly economy with a cut with chance 1/4. |
| `exit_shut_gate_NEGATIVE` | At the closed node after a first cut, some household cannot even keep the claims it brought in. Leaving is not the right to invest. |
| `exit_no_labour_NEGATIVE` | The household that never works in `owner_risk_witness` consumes exactly nothing after leaving. Positive consumption after leaving needs labour. |

Built on `CompleteLoopAmendFloor.exit_always` and `exit_consumes`, applied to the infinite tree, with returns and incomes supplied by the chain of `CompleteLoopVoteTreeJoin.complete_no_last_date`.

Limits. One household leaves; the others, the votes and the rule are as in the equilibrium. Inside the subtree below the leaving node the gates may be anything; outside it, a gate shut by a new rule was already shut. After leaving, consumption is income from work alone.
