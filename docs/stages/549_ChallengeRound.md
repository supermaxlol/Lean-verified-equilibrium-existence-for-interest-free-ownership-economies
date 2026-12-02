# Stage 549: ChallengeRound

File: [`formal/ChallengeRound.lean`](../../formal/ChallengeRound.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

A challenge round against coordinated false reports.

Stages 541 and 547 show that paying attesters for agreeing with the outcome supports coordinated false reports, and
fails when one attester is pivotal. Here a challenger may dispute the outcome by posting a bond `D`; a check that
sees the truth `θ` (a court, a delayed oracle, an audit) then fixes the final outcome. Attesters are paid against the
final outcome.

(i) `final_true`: if a challenger disputes every wrong outcome, the final outcome is the truth.
(ii) `truth_dominant`: then reporting the truth is strictly better than lying for every attester, whatever the others
     report, when `−S < R` (the private gain no longer depends on reports).
(iii) `challenge_pays`: the challenger gains when a share `ρ` of the stakes slashed from `m` wrong reporters exceeds
      the bond plus the cost of the check.

Status: PROVED for this model. Everything rests on the check seeing the truth and on a challenger who watches and is
paid enough: if the check can be wrong or captured, or nobody challenges, the earlier results (541, 547) apply.
Groups of attesters are stage 553 (`CoalitionChallenge`). Who runs the check and why it is trusted is OUT OF
SCOPE (an institutional matter).
