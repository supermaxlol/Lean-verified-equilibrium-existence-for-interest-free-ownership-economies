# Stage 865 — AlphaFairOwnershipDistribution (α-fair social welfare and indivisible share-lot fair division)

Status: PARTIAL as an ownership-economy result (standalone α-fairness / fair-division mathematics PROVED)

File: [`formal/AlphaFairOwnershipDistribution.lean`](../../formal/AlphaFairOwnershipDistribution.lean) (9 audited declarations; imports Mathlib; ported and adapted from `PaperLib.Optimization.AlphaFairness` and `PaperLib.GameTheory.FairDivision`, The PaperLib contributors, Apache 2.0 license, with ownership distribution fairness bridges). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Formalises distributional welfare criteria for both divisible ownership shares (`α`-fairness from utilitarian `α = 0` through proportional fairness `α = 1` to maximin `α → ∞`) and indivisible ownership lots (EF1 vs. Budish maximin share MMS).

## Proved

- **`α`-fair optimality & uniqueness** (`isMaxOn_alphaFairnessObj_iff_pos_and_forall_sum_le`, `isMaxOn_alphaFairnessObj_budgetSimplexTwo_oneVec`, `eq_oneVec_of_isMaxOn_budgetSimplexTwo`).
- **EF1 / MMS separation** (`exists_isAllocationOn_isEF1On_not_isMMS`, `exists_isAllocationOn_isMMS_not_isEF1On`).
- **Ownership fairness bridges** (`equal_ownership_unique_alpha_fair_opt`, `indivisible_share_ef1_mms_separation`): prove equal ownership is the unique `α`-fair optimum on the symmetric budget simplex for every `α > 0` while utilitarian `α = 0` permits unequal optima, and package the exact mutual incomparability of EF1 and MMS for indivisible ownership lots.

## Not claimed

- Universal coexistence of EF1 and MMS across arbitrary additive valuations.

Correction (fix brief): the equal-ownership uniqueness bridge is proved only for two households on `budgetSimplexTwo` (the general α-fair maximiser-uniqueness theorem is for arbitrary finite index sets); this is a standalone port importing only Mathlib, not joined to the ownership economy.

## Witness and NEGATIVE (backfill)

Added in this backfill round: `equal_ownership_unique_alpha_fair_opt_witness` applies `equal_ownership_unique_alpha_fair_opt` by name at `α = 1` (unique maximiser `![(1 : ℝ), 1]` on `budgetSimplexTwo`); `equal_ownership_unique_alpha_fair_opt_NEGATIVE` is the same simplex dropping the single named hypothesis `hα : 0 < α` (`α = 0`), where two distinct allocations both maximise `alphaFairnessObj 0`, so uniqueness fails. Qualified `#print axioms` lines were added for both new declarations (audited count 7 → 9). No existing statement was weakened or changed. **Label mismatch flagged:** the formal header carries no `Status:` label, so the note label **PARTIAL as an ownership-economy result (standalone α-fairness / fair-division mathematics PROVED)** cannot be aligned to a formal-header label; it is left unchanged and not upgraded.
