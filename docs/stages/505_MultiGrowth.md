# Stage 505: MultiGrowth

Status: PROVED

File: [`formal/MultiGrowth.lean`](../../formal/MultiGrowth.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 9 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Growth with many projects.

Setting of stage 498 (scale follows total savings, assumed) with any number of projects, no start-up
cost and `√θ_j ≤ K_j`. Household beliefs, shares and saving rates may differ.

(i) `slack`: every project's capacity is `X_j = A θ_j q_j`, where `A` is total savings.
(ii) `price_sphere`: prices satisfy `Σ θ_j q_j² = 1`, so the founders' surplus is `A/2`.
(iii) `output_bounds`: output is between `A lo` and `A hi` with `lo = min_j R_sj √θ_j` (any lower bound)
      and `hi = √(Σ_j θ_j R_sj²)`.
(iv) `multi_bounds`: total savings grow by a factor between `β₀ (lo + 1/2)` and `β₁ (hi + 1/2)`, where
     `β₀ ≤ β_h ≤ β₁`, whatever the distribution of savings.
(v) `multi_grows`, `multi_shrinks`: totals tend to infinity if the lower factor is at least `g > 1` in
    every state that occurs, and to zero if the upper factor is at most `g < 1`.

Between the two bounds the factor depends on the distribution of savings and beliefs; no exact
long-run rate is claimed. Start-up costs and binding capacity are not covered.

## Witness/NEGATIVE backfill
- `multi_bounds_witness`: stage 498's `growthWitnessEconomy` (one state/project/household, `θ = K = ![1]`, `c = ![0]`, payoff `![![2]]`, saving rate `1/2`), savings `![4]`, state `0`, `β₀ = β₁ = 1/2`, `lo = 2 = R√θ`; every hypothesis checked, a step exists by `gstep_exists`, and `multi_bounds` is applied.
- `multi_bounds_NEGATIVE`: same economy/savings/state/step/`β₁`/`lo`, named hypothesis `hβ0` (`β₀ ≤ β_h`) dropped at `β₀ = 1`; the claimed lower bound `10` exceeds the true upper bound `(1/2)(√4 + 1/2)·4 = 5`, so the lower-bound conclusion fails.
- Composition: `multi_bounds` itself composes `output_bounds`/`surplus_half` with the pooling accounts. Between the bounds the factor still depends on the distribution; no exact long-run rate, start-up costs or binding capacity claimed.
