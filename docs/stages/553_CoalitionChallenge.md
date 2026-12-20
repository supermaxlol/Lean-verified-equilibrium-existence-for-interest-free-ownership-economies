# Stage 553: CoalitionChallenge

File: [`formal/CoalitionChallenge.lean`](../../formal/CoalitionChallenge.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Groups of attesters under a challenge round.

Stage 549 shows that with a challenger and a check that sees the truth, each attester's best report is the truth
whatever the others do. Here groups are covered.

(i) `pay_own`: once the final outcome is the truth, an attester's pay depends only on its own report.
(ii) `coalition_proof`: from the all-truthful profile, any change of reports (by any group) leaves some changed attester
     strictly worse off. So no group can coordinate on a deviation that helps all its members: truthful reporting is a
     strong equilibrium.

Status: PROVED for this model, under stage 549's assumptions (the check sees the truth; someone challenges every wrong
outcome). Side payments within a group are stage 560 (`SidePayments`).

Witness/NEGATIVE backfill: `coalition_proof_witness` applies the headline to three attesters, reward `2`, stake `1`, gain `5`, reports `![false, true, true]`. `coalition_proof_NEGATIVE` drops `-S < R` (`hRS`) with reward `-2`: the deviator is paid `4` against `3` for truth. Label unchanged: PROVED under stage 549 assumptions; side payments are stage 560.
