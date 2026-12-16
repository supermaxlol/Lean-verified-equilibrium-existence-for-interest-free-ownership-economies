# Stage 492: ProtectionFunding

Status: PROVED

File: [`formal/ProtectionFunding.lean`](../../formal/ProtectionFunding.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Protection funding determined inside the ownership equilibrium.

A mutual protection pool is one of the issues `p` of the stage-490 equilibrium. A member's
contribution is `q_p u_hp`, the pool's capital is its financed capacity `X_p = Σ_h u_hp`, its price
is `q_p`, and it pays `R s p` per unit in state `s`. Existence, uniqueness of pool capital, and the
price of cover when the pool is financed are therefore stage 490. This stage says when the pool
is financed and how much it protects.

(i) `issue_covers_cost`: the proceeds of every issue, the pool included, cover its real cost.
(ii) `wealth_lower`: `S_h π_hs R_sj ≤ q_j W_hs` for every household, state and issue, so the price of
     cover bounds from below the wealth of every household in every state the pool covers.
(iii) `interior_price`: a financed issue below capacity is priced at marginal cost `c_j + X_j/θ_j`.
(iv) `pool_financed`: if in one covered state the other issues at full capacity pay in total less
     than `Σ_h S_h π_hs R_sp / c_p`, the pool is financed.
(v) `pool_threshold`: exact case. A productive issue pays `1` in the normal state and `ℓ` in the loss
    state and has no start-up cost; the pool pays `1` in the loss state only. With a common loss
    probability `p`, the pool is financed exactly when `θ (ℓ c)² < p² Σ_h S_h`.

Limits: the pool covers shared states, not one household's private loss; its cover is fully
funded capacity, so there is no promise beyond the capital raised; moral hazard, adverse selection
and claim verification are not in this stage. Households may choose to contribute nothing.
