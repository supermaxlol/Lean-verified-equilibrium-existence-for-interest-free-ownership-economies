# Stage 515: CostlyGrowth

Status: PROVED

File: [`formal/CostlyGrowth.lean`](../../formal/CostlyGrowth.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 10 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Growth with start-up costs and capacity limits, beliefs and saving rates differing.

Setting of stage 498 (scale follows total savings, assumed). Stage 505 needed no start-up cost and slack capacity.

(i) `surplus_le`, `surplus_lower`, `surplus_slack`: founders' surplus is at most total savings `A` and at least
    `(A − Σ c_j X_j)/2`, with equality when no capacity binds.
(ii) `half_fails`: with slack capacity and a financed project with a start-up cost, surplus is below `A/2`. So the
     stage-505 value does not extend.
(iii) `some_financed`: if `ℓ_j ≤ K_j`, `ℓ_j > 0` and `(c_j + ℓ_j/θ_j) ℓ_j ≤ 1/n`, some project has `X_j ≥ A ℓ_j`.
(iv) `costly_bounds`: total savings grow by a factor between `β₀ lo` and `β₁ (Σ_j R_sj K_j + 1)`, where `lo ≤ R_sj ℓ_j` for all `j`.
(v) `costly_grows`, `costly_shrinks`: sufficient conditions for growth and decline.

Limits: bounds only, and wide ones; the lower factor ignores the surplus. With common beliefs and saving
rates the exact factor is in stage 511, which allows start-up costs and binding capacity.

Witness/NEGATIVE (fix pass): `costly_bounds_witness` (`growthWitnessEconomy`, savings `![4]`, `ℓ = ![1/2]`, `lo = ![1]`); `costly_shrinks_hg_drop_NEGATIVE` drops `hg` at `g = 2` with the rate bound retained — totals stay ≥ `4`, so no convergence to `0`. Axiom audits for both added.
