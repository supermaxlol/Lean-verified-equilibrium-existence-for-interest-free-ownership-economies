# Vote equilibria with no last date

Module: `CompleteLoopVoteTreeCut.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

| Result | Content |
| --- | --- |
| `vote_equilibrium_no_last_date` | From `VoteBase` and `InfOK` (levies at most `lbar`, at most `k` closures in a row, positive chances that add up on the infinite tree of shocks), a vote equilibrium with no last date exists (`VInf.VoteEq`). Capital stays in `[m0, M]`, capacity carried out in `[cT, ch]`. |
| `no_last_date_witness` | The year economy on the infinite line of dates meets the conditions. |
| `owner_no_last_date_witness` | One household owns all claims at the start and never works. Chosen hours, a levy of 1% of output, curvature `3/2`. |
| `CompleteLoopVoteTreeJoin.no_means_inf_NEGATIVE` | A household with neither labour nor claims leaves no vote equilibrium. |
| `safe_plan`, `CompleteLoopTreeCatch.catch_limit` | Each household has a plan it can follow on every cut, whose value adds up. So best plans on the cuts converge to a best plan. |
| `cuts_finEq`, `flat_opt` | The earlier way, for households that all work. Every cut has a vote equilibrium that is a finite-date equilibrium of one family; flattening the utility below a floor that may depend on the cut changes no best plan. |
| `limit_core` | Node laws, best plans (catching up) and the band in the limit. |
| `slopes_of_limit` | The ballots' slopes pass to the limit. |
| `split_unbeaten_inf`, `invest_unbeaten_inf` | Through the gain bound, no decisive coalition gains on either ballot. |

Conventions. A gain is read weakly, so "no coalition gains" is strong. A gain keeps the plan outside the
subtree below the node. Voters value changes in incomes at the returns in force.

Limits. The gain bound needs financing open or closed where income rises (`gain_NEGATIVE`). Each
household has some labour, or starts with some claims and has `β (1 - δ)^(1 - σ) < 1`. The condition uses the worst
return, so it is stronger than it has to be. It can't be dropped
(`CompleteLoopPatientOwner.patient_owner_NEGATIVE`).

Labour, the limits of the ballot and the voting rule may differ from node to node, within `NodeData`. When they are
not named, they are the same everywhere (`nodeData_same`).
