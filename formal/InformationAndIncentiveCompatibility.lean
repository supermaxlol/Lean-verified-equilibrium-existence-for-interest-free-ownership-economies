/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IncentiveCompatibleAllocation

/-!
# InformationAndIncentiveCompatibility (Stage 1564)

TEER roadmap 1517--1616, Stage 1564: `InformationAndIncentiveCompatibility`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `IncentiveCompatibleAllocation.truthful_efficiency` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `IncentiveCompatibleAllocation.truthful_efficiency`)
* `welfare_not_above_max_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace InformationAndIncentiveCompatibility

noncomputable section

theorem headline (v w : ℝ) :
    max v w ≤ IncentiveCompatibleAllocation.welfareAt v w v w := by
  have h := IncentiveCompatibleAllocation.truthful_efficiency v w
  rw [h.1]


/-- NEGATIVE: truthful welfare at values five and three is the
maximum five, not above it. A misreport that allocates to the
lower value gives welfare three. -/
theorem welfare_not_above_max_NEGATIVE :
    IncentiveCompatibleAllocation.welfareAt 5 3 5 3 = 5 ∧
    ¬ (5 < IncentiveCompatibleAllocation.welfareAt 5 3 5 3) ∧
    IncentiveCompatibleAllocation.welfareAt 5 3 0 10 = 3 ∧
    IncentiveCompatibleAllocation.welfareAt 5 3 0 10 < max 5 3 := by
  have h := IncentiveCompatibleAllocation.truthful_efficiency 5 3
  refine ⟨by rw [h.1]; norm_num, by rw [h.1]; norm_num, ?_, ?_⟩ <;>
    simp [IncentiveCompatibleAllocation.welfareAt,
      IncentiveCompatibleAllocation.allocOneAt,
      IncentiveCompatibleAllocation.allocTwoAt]
  norm_num


theorem witness_concrete :
    max (2 : ℝ) 7 ≤
      IncentiveCompatibleAllocation.welfareAt 2 7 2 7 ∧
    IncentiveCompatibleAllocation.welfareAt 2 7 2 7 = 7 := by
  have h := IncentiveCompatibleAllocation.truthful_efficiency 2 7
  exact ⟨headline 2 7, by rw [h.1]; norm_num⟩

#print axioms InformationAndIncentiveCompatibility.headline
#print axioms InformationAndIncentiveCompatibility.welfare_not_above_max_NEGATIVE
#print axioms InformationAndIncentiveCompatibility.witness_concrete

end

end InformationAndIncentiveCompatibility
