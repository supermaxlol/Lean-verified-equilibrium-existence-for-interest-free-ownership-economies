# Stage 531: ShareDynamics

Status: PROVED

File: [`formal/ShareDynamics.lean`](../../formal/ShareDynamics.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Ownership shares over many periods.

Shares `x h` evolve by `x' h = (x h · g h + e h) / ∑ (x k · g k + e k)`, where `g h ≥ 0` is household `h`'s return
factor this period and `e h ≥ 0` its new contribution.

(i) `shares_sum`, `shares_nonneg`: shares stay a distribution.
(ii) `ratio_step`: without contributions, the ratio of two shares is multiplied by the ratio of returns.
(iii) `concentrates`: if `g k ≤ c · g h` every period with `c < 1`, then `x k / x h → 0` (concentration).
(iv) `excluded`: a household with zero share and no contribution keeps zero share (exclusion without entry).
(v) `entry`: any positive contribution gives a positive share next period.
(vi) `equal_returns`: with equal returns and no contributions, shares never change.

Limits: returns are given, not derived from an equilibrium; convergence of shares under random returns is open.
