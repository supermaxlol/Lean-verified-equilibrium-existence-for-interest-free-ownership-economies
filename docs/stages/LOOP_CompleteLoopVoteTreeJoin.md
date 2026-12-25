# The complete loop with no last date, for any levy rule

Module: `CompleteLoopVoteTreeJoin.lean`. Label: **PROVED**, with a NEGATIVE. Author: Shehzad Ahmed.

| Result | Content |
| --- | --- |
| `complete_no_last_date` | Under the conditions of `VoteBase`, any levy rule with levies at most `lbar` and at most `k` closures in a row, positive chances at every history: a vote equilibrium with no last date, the chain at every node with every use of output named, the settlement between each node and the next, and the bands. |
| `complete_hours` | With chosen hours, the labour market clears at every node. |
| `tight_no_last_date`, `refill_no_last_date`, `amended_no_last_date` | The tight rule, the rule that refills to a ceiling when no shock is a lasting jump in costs, and any amendment that keeps the two limits. |
| (in `CompleteLoopRepairReserveInfinite`) | Surges that pass, with no bound on their number, paid from a reserve. |
| `risk_witness` | Chosen hours, votes by claims, the tight rule and a cut with chance 1/4; a closed node. |
| `owner_risk_witness` | The same shocks and rules, with curvature 3/2 and one household that owns all claims at the start and never works. |
| `no_means_inf_NEGATIVE` | A household with neither labour nor claims leaves no equilibrium. |

What the headline takes as given. The cost of work is an input (`VData.work`). `VoteBase.work_sum` asks that these costs add
up to the output that is left after capital, compute and net pay. With chosen hours it is proved to be the real cost of the
hours people choose (`CompleteLoopVoteTreeRange.hours_work`). With fixed hours it is zero. Each ballot changes one node's split,
or one node's investment, at given later returns.

Limits. Every household has some labour or some claims at the start. A household that never works needs `β (1 - δ)^(1 - σ) < 1`; this can't be dropped (`CompleteLoopPatientOwner.patient_owner_NEGATIVE`). An economy
in which a lasting jump in costs can happen is not covered here, since every shock can come again. With shocks that depend on the
history and at most `N` such jumps along each, it is `CompleteLoopRepairLasting.lasting_no_last_date`. Jumps that pass are covered. The shock
nobody forecast is not joined here.

A vote on the split that moves hours is `CompleteLoopHoursVoteJoin.hours_loop`, with no last date. A rule caps the use of compute there. It never binds when compute is scarce at the start and wears out fast enough
(`CompleteLoopHoursVoteCut.split_votes`).
