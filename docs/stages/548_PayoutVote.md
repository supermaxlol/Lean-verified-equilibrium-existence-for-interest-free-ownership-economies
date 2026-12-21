# Stage 548: PayoutVote

File: [`formal/PayoutVote.lean`](../../formal/PayoutVote.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Owners who value both growth and today's payout.

Stage 540 lets owners vote on the scale share `σ` when they value only the growth bound. Here owner `k` values
`V k σ = p k σ + g k σ`: a payout part `p k` (what is paid out now, which falls with `σ`) and a growth part `g k`.

(i) `payout_vote`: if both parts are concave on `[0, 1]` and continuous, some share is beaten by no other share by any
    majority of weight (stage 494's `condorcet`).
(ii) `growth_not_chosen`: an explicit case where every owner strictly prefers `σ = 0` to the share that maximises the
     growth bound, so the vote can settle below the growth-maximising share.

Status: PROVED. Concavity is assumed, not derived: the min-of-sides bound of stage 537 is concave when both sides are
(e.g. affine), and payout `1 − σ` is affine. Owners who value payout highly may vote for less scale than growth
alone would pick; whether that is good is not a question this stage answers.

Four tests: `payout_vote_witness` constructs two weight-`1` owners with payout part `1 - σ` and growth part `σ / 2`, both concave and continuous, then applies `payout_vote`. `payout_vote_NEGATIVE` drops the named hypothesis `hw` (nonnegative weights): with weights `(-1,0)` every share fails against itself (`-1 ≤ -2` is false). Composition: passes — `payout_vote` uses stage 494's `PoolVote.condorcet`. Hollow: the undefeated share is derived from concavity via the median voter result, not supplied.
