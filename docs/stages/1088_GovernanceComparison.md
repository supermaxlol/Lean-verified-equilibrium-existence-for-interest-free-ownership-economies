# Stage 1088: GovernanceComparison (comparing governance systems)

File: [`formal/GovernanceComparison.lean`](../../formal/GovernanceComparison.lean) (4 audited declarations; imports Mathlib, `GovernanceWelfare`, `ConstitutionEquilibrium`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `mix_total`, `mix_floor`: a payout rule mixing pro rata and equal parts pays exactly `T` and gives everyone at least `μ T / N`.
* `mix_gap`: the reward for holding more is `(1 - μ) T` per unit share.
* `mix_tradeoff` (NEGATIVE): floor times `N` plus the reward rate is always `T`, so a rule cannot raise both.

**Built on.** Stages 432 (`pro_rata_not_utilitarian_432`, `equal_violates_rights_432`, `full_payout_432`), 806 (`constitution_806`).

Status: **PROVED**.

## Not claimed

Which mixture is best.
