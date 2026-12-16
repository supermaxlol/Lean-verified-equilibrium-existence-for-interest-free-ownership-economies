/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CreditorPriority

/-!
# ClaimPriorityAndAssetEncumbrance (Stage 1554)

TEER roadmap 1517--1616, Stage 1554: `ClaimPriorityAndAssetEncumbrance`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `CreditorPriority.absolute_priority` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `CreditorPriority.absolute_priority`)
* `short_resources_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace ClaimPriorityAndAssetEncumbrance

noncomputable section

theorem headline {r Ps Pj : ℝ}
    (h : 0 < min Pj (max (r - Ps) 0)) : Ps ≤ r ∧ min Ps r - Ps = 0 := by
  have hEq := CreditorPriority.absolute_priority h
  have hle : Ps ≤ r := by
    have hmin := min_le_right Ps r
    rw [hEq] at hmin
    exact hmin
  exact ⟨hle, by rw [hEq]; ring⟩


/-- NEGATIVE: same priority model as the witness, with the positive
junior-payment hypothesis dropped. Resources five against senior
due ten leave the senior claim short. -/
theorem short_resources_NEGATIVE :
    ¬ (0 < min (10 : ℝ) (max (5 - 10) 0)) ∧
    ¬ ((10 : ℝ) ≤ 5) ∧ min (10 : ℝ) 5 ≠ 10 := by
  norm_num


theorem witness_concrete :
    (5 : ℝ) ≤ 10 ∧ min (5 : ℝ) 10 - 5 = 0 ∧
    min (5 : ℝ) 10 = 5 := by
  have h := headline (r := 10) (Ps := 5) (Pj := 10) (by norm_num)
  exact ⟨h.1, h.2, by norm_num⟩

#print axioms ClaimPriorityAndAssetEncumbrance.headline
#print axioms ClaimPriorityAndAssetEncumbrance.short_resources_NEGATIVE
#print axioms ClaimPriorityAndAssetEncumbrance.witness_concrete

end

end ClaimPriorityAndAssetEncumbrance
