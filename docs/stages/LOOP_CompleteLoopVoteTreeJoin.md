# The complete loop with no last date, for any levy rule

Module: `CompleteLoopVoteTreeJoin.lean`. Label: **PROVED**, with a NEGATIVE. Author: Shehzad Ahmed.

| Result | Content |
| --- | --- |
| `complete_no_last_date` | Any levy rule with levies at most `lbar` and at most `k` closures in a row, positive chances at every history: a vote equilibrium with no last date, the chain at every node with every use of output named, the settlement between each node and the next, and the bands. |
| `complete_hours` | With chosen hours, the labour market clears at every node. |
| `tight_no_last_date`, `refill_no_last_date`, `amended_no_last_date` | The tight rule, the rule that refills to a ceiling when no shock is a lasting jump in costs, and any amendment that keeps the two limits. |
| (in `CompleteLoopRepairReserveInfinite`) | Surges that pass, with no bound on their number, paid from a reserve. |
| `risk_witness` | Chosen hours, votes by claims, the tight rule and a cut with chance 1/4; a closed node. |
| `owner_risk_witness` | The same, with one household that owns all claims at the start and never works. |
| `no_means_inf_NEGATIVE` | A household with neither labour nor claims leaves no equilibrium. |

Limits. A household that never works needs `β (1 - δ)^(1 - σ) < 1`; this can't be dropped (`CompleteLoopPatientOwner.patient_owner_NEGATIVE`). An economy
in which a lasting jump in costs can happen is not covered, since every shock can come again. Such jumps are covered up to a last
date (`CompleteLoopRepairSurge.votes_surge`), and with no last date they are **OPEN**. Jumps that pass are covered. The shock
nobody forecast is not joined here.

A vote on the split that moves hours is `CompleteLoopHoursVoteJoin.hours_loop`, with no last date and some labour in every
household. A rule caps the use of compute there. It never binds when compute is scarce at the start and wears out fast enough
(`CompleteLoopHoursVoteCut.split_votes`).
