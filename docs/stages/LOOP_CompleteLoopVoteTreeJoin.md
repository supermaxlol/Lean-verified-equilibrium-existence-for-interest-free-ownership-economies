# The complete loop with no last date, for any levy rule

Module: `CompleteLoopVoteTreeJoin.lean`. Label: **PROVED**, with a NEGATIVE. Author: Shehzad Ahmed.

| Result | Content |
| --- | --- |
| `complete_no_last_date` | Any levy rule with levies at most `lbar` and at most `k` closures in a row, positive chances at every history: a vote equilibrium with no last date, the chain at every node with every use of output named, the settlement between each node and the next, and the bands. |
| `complete_hours` | With chosen hours, the labour market clears at every node. |
| `tight_no_last_date`, `refill_no_last_date`, `amended_no_last_date` | The tight rule, the rule that refills with surges that last (at most N along any history), and any amendment that keeps the two limits. |
| `reserve_no_last_date` | Surges that pass, with no bound on their number, paid from a reserve; the bill is its own use of output. Witness at yearly numbers. |
| `risk_witness` | Chosen hours, votes by claims, the tight rule and a cut with chance 1/4; a closed node. |
| `no_means_inf_NEGATIVE` | A household with neither labour nor claims leaves no equilibrium. |

Limits. Every household has some labour. Surges that last need a bound on their number; surges that pass need none. The shock nobody
forecast is not joined here.
