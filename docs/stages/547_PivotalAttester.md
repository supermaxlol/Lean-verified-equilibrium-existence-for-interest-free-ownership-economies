# Stage 547: PivotalAttester

File: [`formal/PivotalAttester.lean`](../../formal/PivotalAttester.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Attesters who decide the outcome.

Stage 541 covers attesters who cannot change the outcome alone. Here one attester is pivotal: the outcome follows
its report.

(i) `pivotal_diff`: a pivotal attester's payoff from saying yes minus saying no is exactly its private gain `g`.
    Reward and slash cancel: whatever it says, it agrees with the outcome.
(ii) `unanimity_pivotal`: under unanimity (`k = n`), when all others say yes, each attester is pivotal.
(iii) `truth_fails`: so under unanimity, if the truth is yes and an attester loses from acceptance (`g < 0`), reporting
      no is strictly better than reporting the truth: truthful reporting is not an equilibrium, for any `R`, `S`.

Status: PROVED. Stake and slash cannot discipline a pivotal attester, because payment follows the outcome its own
report decides. What would work is a check against something outside the reports; see stage 549.
