# Stage 494: PoolVote

Status: PROVED

File: [`formal/PoolVote.lean`](../../formal/PoolVote.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 10 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

The pooling rate is voted on, and the pool covers private losses.

Household `h` has income `y h s > 0` in state `s`; a state lists every household's outcome, so a loss
may be private to one household. Pooling at rate `τ ∈ [0,1]` leaves `(1-τ) y h s + τ Y s`, where
`Y s` is mean income. Households value it by expected log utility with their own beliefs.

(i) `weighted_median`, `condorcet`: with voting weights `w ≥ 0` and concave preferences on `[0,1]`,
    the weighted median peak is a Condorcet winner: against any alternative, voters
    holding at least half of the weight weakly prefer it.
(ii) `pool_vote`: a pooling rate that no rival rate defeats exists, for any voting weights.
(iii) `wants_pool_iff`: household `h` prefers some positive pooling to none exactly when
      `Σ_s π_hs Y_s / y_hs > 1`.
(iv) `full_pool_iff`: full pooling is `h`'s best rate exactly when `Σ_s π_hs y_hs / Y_s ≤ 1`.
(v) `full_pool_all`: under common beliefs all households rank full pooling first only if each
    has expected income share `Σ_s π_s y_hs / Y_s` exactly one. Otherwise somebody loses.
(vi) `pool_vote`, last part: if households wanting some pooling hold a strict majority of votes,
     that rate is strictly positive.

Limits: incomes are observed and not affected by the rate (no moral hazard, no hidden losses);
membership is compulsory once the vote is taken.

## Witness/NEGATIVE backfill
- `pool_vote_witness`: two households, two states, beliefs `![1/2, 1/2]` for both, incomes `![![1, 3], ![3, 1]]`, equal weights `![1, 1]`; all hypotheses checked and `pool_vote` applied.
- `pool_vote_NEGATIVE`: same beliefs/incomes, named hypothesis `hw` (nonnegative weights) dropped at `w = ![-1, -1]` (`hp`, `hy` retained); against rival `x = m` all voters weakly prefer `m`, so undefeatedness would read `-2 ≤ 2 * (-2)`, false — no such rate exists.
- Composition: `pool_vote` itself composes `condorcet`/`weighted_median` with `peak_exists`, `V_concave` and `wants_pool_iff`. Moral hazard/hidden losses remain outside the stage, as above.
