# Stage 864 — StrategyProofAllocationVCG (strategy-proof VCG / Clarke project allocation and Gale–Shapley stable matching)

Status: PROVED

File: [`formal/StrategyProofAllocationVCG.lean`](../../formal/StrategyProofAllocationVCG.lean) (10 audited declarations; imports Mathlib; ported and adapted from `PaperLib.Optimization.VickreyClarkeGroves`, `PaperLib.GameTheory.QuasilinearVCG`, and `PaperLib.GameTheory.StableMatching`, The PaperLib contributors, Apache 2.0 license, with ownership allocation and matching bridges). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Adds strategy-proof mechanism design (reverse procurement VCG, Clarke-pivot DSIC + ex-post IR project selection) and two-sided investor–enterprise stable matching (Gale–Shapley + Rural Hospitals invariance) to the governance stack.

## Proved

- **Reverse procurement VCG, Clarke pivot, and Gale–Shapley stable matching** (`procurement_informationRent_nonneg`, `isDSIC_clarkePayment`, `isExPostIROn_clarkePayment`, `not_isDSIC_zero_of_maximizesWelfare`, `nonempty_stableMatchings`, `isSome_eq_of_isStableMatching`).
- **Clarke project allocation bridge (`clarke_project_allocation_dsic_and_ir`)**: proves simultaneous utilitarian welfare maximisation, dominant-strategy incentive compatibility, and ex-post individual rationality on all nonnegative valuations.
- **Investor–enterprise matching bridge (`investor_enterprise_stable_matching_invariance`)**: proves existence of stable matchings and invariance of the matched investor/enterprise sets across all stable matchings.

## Not claimed

- Budget balance of Clarke-pivot transfers or uniqueness of stable matchings (user-optimal and arm-optimal matchings can differ).

## Witness and NEGATIVE (backfill)

Added in this backfill round: `clarke_project_allocation_dsic_and_ir_witness` applies `clarke_project_allocation_dsic_and_ir` by name at `I = Fin 2`, `Ω = Fin 2`; `clarke_project_allocation_dsic_and_ir_NEGATIVE` is the same mechanism with welfare maximisation and DSIC retained, dropping the single named hypothesis `hnonneg : ∀ i, ∀ v_i ∈ V i, ∀ a, 0 ≤ v_i a` (nonnegative valuations, from `isExPostIROn_clarkePayment` behind the bridge) by allowing signed valuations, where unrestricted ex-post IR fails (`not_isExPostIR_clarkePayment`). Qualified `#print axioms` lines were added for both new declarations (audited count 8 → 10). No existing statement was weakened or changed. **Label mismatch flagged:** the formal header carries no `Status:` label, so the note label **PROVED** cannot be aligned to a formal-header label; it is left unchanged and not upgraded.
