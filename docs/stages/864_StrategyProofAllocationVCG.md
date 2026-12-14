# Stage 864 — StrategyProofAllocationVCG (strategy-proof VCG / Clarke project allocation and Gale–Shapley stable matching)

Status: PROVED

File: [`formal/StrategyProofAllocationVCG.lean`](../../formal/StrategyProofAllocationVCG.lean) (8 audited declarations; imports Mathlib; ported and adapted from `PaperLib.Optimization.VickreyClarkeGroves`, `PaperLib.GameTheory.QuasilinearVCG`, and `PaperLib.GameTheory.StableMatching`, The PaperLib contributors, Apache 2.0 license, with ownership allocation and matching bridges). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

## Why this stage

Adds strategy-proof mechanism design (reverse procurement VCG, Clarke-pivot DSIC + ex-post IR project selection) and two-sided investor–enterprise stable matching (Gale–Shapley + Rural Hospitals invariance) to the governance stack.

## Proved

- **Reverse procurement VCG, Clarke pivot, and Gale–Shapley stable matching** (`procurement_informationRent_nonneg`, `isDSIC_clarkePayment`, `isExPostIROn_clarkePayment`, `not_isDSIC_zero_of_maximizesWelfare`, `nonempty_stableMatchings`, `isSome_eq_of_isStableMatching`).
- **Clarke project allocation bridge (`clarke_project_allocation_dsic_and_ir`)**: proves simultaneous utilitarian welfare maximisation, dominant-strategy incentive compatibility, and ex-post individual rationality on all nonnegative valuations.
- **Investor–enterprise matching bridge (`investor_enterprise_stable_matching_invariance`)**: proves existence of stable matchings and invariance of the matched investor/enterprise sets across all stable matchings.

## Not claimed

- Budget balance of Clarke-pivot transfers or uniqueness of stable matchings (user-optimal and arm-optimal matchings can differ).
