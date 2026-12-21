# Stage 509: UnequalSaving

Status: PROVED

File: [`formal/UnequalSaving.lean`](../../formal/UnequalSaving.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 8 clean audits, no sorryAx; 1 linter warning, not errors).

Label: **proved**, under the assumptions below.

Saving when the pool is foreseen and incomes differ.

Setting of stage 503: common beliefs, portfolio payoffs pooled at rate `τ ∈ [0, 1]`, each household counting its own
effect on the pool. Incomes `y_h > 0` and weights `γ_h > 0` may differ. Write `k = keep τ N`, `A` for total savings.

(i) `kkt_iff`: the conditions for the saving choice, allowing zero, hold exactly when
    `S = best = max 0 ((k γ y − (τ/N) A)/(k γ + 1 − τ))`.
(ii) `profile_exists`, `profile_unique`: exactly one profile with total `A > 0` in which every household
     saves `best` given that total; all savings are below income.
(iii) `zero_iff`: a household saves nothing exactly when `k γ y ≤ (τ/N) A`.
(iv) `plan_optimal`: in that profile the plan (consume `y − S`, hold `S/A` of every issue) is optimal among
     all affordable plans, also for households that save nothing.

Limits: those of stage 503 except equal incomes: common beliefs, only portfolio payoffs pooled, and the
rate taken as independent of the household's plan.

## Witness/NEGATIVE backfill
- `profile_exists_witness`: two households, `τ = 1/2`, `N = 2`, weights `γ = ![1, 2]`, unequal incomes `y = ![4, 8]`; every hypothesis checked and `profile_exists` applied.
- `profile_exists_NEGATIVE`: same `τ`/`N`/`γ`, named hypothesis `hy` (positive incomes) dropped at `y = ![-4, -8]`; the profile conclusion fails, as it would require `0 ≤ S 0 < -4`.
- Composition: `profile_exists` composes `best_lt`/`best_nonneg` with the intermediate-value argument on total savings. Common beliefs, pooled portfolio payoffs only, rate independent of own plan, as above.
