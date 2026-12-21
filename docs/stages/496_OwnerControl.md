# Stage 496: OwnerControl

Status: PROVED

File: [`formal/OwnerControl.lean`](../../formal/OwnerControl.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Shareholders vote on a project's risk.

A project chooses `a ∈ [0,1]`, paying `(1-a) A s + a B s` per unit in state `s`. Owner `h` holds
`u h ≥ 0` units and has other wealth `D h s > 0`. Votes are proportional to units held.

(i) `share_vote`: a choice that no rival defeats under one-share-one-vote exists, whatever the
    owners' beliefs.
(ii) `no_stake_no_vote`: an owner without units neither votes nor cares.
(iii) `wants_risk_iff`: an owner prefers some of `B` to pure `A` exactly when
      `Σ_s π_hs u_h (B s - A s) / (D_hs + u_h A s) > 0`, so the same project decision divides owners
      by their other wealth as well as by beliefs.
(iv) `majority_controls`: an owner holding more than half the units gets a choice at least as good
     for it as every rival.

Limits: the decision is taken after issue, and issue prices here do not anticipate it; payoffs are
affine in the decision; no managers, side payments or vote trading.

## Witness/NEGATIVE backfill
- `share_vote_witness`: two owners/states, beliefs `![1/2, 1/2]`, other wealth `![1, 1]`, `A = ![1, 0]`, `B = ![0, 1]`, holdings `u = ![2, 1]`; all hypotheses checked and `share_vote` applied.
- `share_vote_NEGATIVE`: same beliefs/wealth/payoffs, named hypothesis `hu` (nonnegative holdings) dropped at `u = ![-2, -1]` (`hp`, `hD`, `hA`, `hB` retained); against rival `x = m` all owners weakly prefer `m`, so undefeatedness would read `-3 ≤ 2 * (-3)`, false — no such choice exists.
- Composition: `share_vote` itself composes stage-494 `PoolVote.condorcet` with `peak_exists`/`V_concave` via `value_eq`. Managers, side payments and vote trading remain outside the stage, as above.
