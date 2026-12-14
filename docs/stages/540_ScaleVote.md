# Stage 540: ScaleVote

Status: PROVED

File: [`formal/ScaleVote.lean`](../../formal/ScaleVote.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 1 linter warning, not errors).

Label: **proved**, under the assumptions below.

Owners vote on the share of savings spent on scale.

Stage 537 shows that some `σ*` maximises the growth bound `φ σ = min (A σ) (B σ)` (falling savings side `A`, rising
scale side `B`), but leaves open who sets `σ`. Here owners vote. Each owner `k` may hold different beliefs about the
two sides (`A k`, `B k`), and values `σ` through `h k (φ k σ)` with `h k` rising: more growth bound is better.

(i) `peak_left`, `peak_right`: the bound `min A B` is single-peaked around any of its maximisers.
(ii) `vote_undefeated`: the weighted median of the owners' best shares is beaten by no share in the set, by any
     majority of weight.
(iii) `shared_unanimous`: when owners share the same beliefs, the growth-maximising share is weakly preferred by every
      owner to every other share.
(iv) `scale_vote`: stage 527's sides, with owner-specific `β0 L`, `dep`, `κ`: a median share exists on `[0, σm]`.

Limits: owners here value the growth bound only. Owners who also value what is paid out now are stage 548
(`PayoutVote`): a median share still exists with concave values, and the vote need not pick the growth-maximising share. The bound is a sufficient condition
for growth (stage 527), not the growth rate itself.
