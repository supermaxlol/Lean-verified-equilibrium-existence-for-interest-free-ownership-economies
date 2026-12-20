# Stage 1088: GovernanceComparison (comparing governance systems)

File: [`formal/GovernanceComparison.lean`](../../formal/GovernanceComparison.lean) (7 audited declarations; imports Mathlib, `GovernanceWelfare`, `ConstitutionEquilibrium`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `mix_total`, `mix_floor`: a payout rule mixing pro rata and equal parts pays exactly `T` and gives everyone at least `μ T / N`.
* `mix_gap`: the reward for holding more is `(1 - μ) T` per unit share.
* `mix_tradeoff` (NEGATIVE): floor times `N` plus the reward rate is always `T`, so a rule cannot raise both.

* `mix_pro_rata_composition`: `mix_total` composed with Stage 432's `pro_rata_not_utilitarian_432`, applied in the proof (not merely cited); witness at shares `![1, 0]`, `μ = 1 / 2`, payout `10`; NEGATIVE drops shares summing to one and the mix pays `15`, not `10`. PARTIAL integration: `equal_violates_rights_432`, `full_payout_432` and `constitution_806` remain aliases not used in proofs.

**Built on.** Stages 432 (`pro_rata_not_utilitarian_432`, `equal_violates_rights_432`, `full_payout_432`), 806 (`constitution_806`).

Status: **PROVED**.

## Not claimed

Which mixture is best.
