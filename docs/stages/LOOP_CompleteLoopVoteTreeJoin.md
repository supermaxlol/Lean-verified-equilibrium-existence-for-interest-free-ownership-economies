# The complete loop with no last date, for any levy rule

Module: `CompleteLoopVoteTreeJoin.lean`. Label: **PROVED**, with a NEGATIVE. Author: Shehzad Ahmed.

| Result | Content |
| --- | --- |
| `complete_no_last_date` | Any levy rule with levies at most `lbar` and at most `k` closures in a row, positive chances at every history: a vote equilibrium with no last date, the chain at every node with every use of output named, the settlement between each node and the next, and the bands. |
| `complete_hours` | With chosen hours, the labour market clears at every node. |
| `tight_no_last_date`, `refill_no_last_date`, `amended_no_last_date` | The tight rule, the rule that refills with passing surges, and any amendment that keeps the two limits. |
| `risk_witness` | Chosen hours, votes by claims, the tight rule and a cut with chance 1/4; a closed node. |
| `owner_risk_witness` | The same, with one household that owns all claims at the start and never works. |
| `no_means_inf_NEGATIVE` | A household with neither labour nor claims leaves no equilibrium. |

Limits. A household that never works needs `β (1 - δ)^(1 - σ) < 1`; whether this can be dropped is OPEN. The refill rule needs a bound on surges. The shock nobody
forecast is not joined here.
