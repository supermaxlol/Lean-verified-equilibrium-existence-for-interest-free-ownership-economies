# Stage 509: UnequalSaving

Status: PROVED

File: [`formal/UnequalSaving.lean`](../../formal/UnequalSaving.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx; 1 linter warning, not errors).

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
