/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DisputeAppealAndResolution

/-!
# DisputeAppealAndEconomicResolution (Stage 1555)

TEER roadmap 1517--1616, Stage 1555: `DisputeAppealAndEconomicResolution`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `DisputeAppealAndResolution.standing_leg` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `DisputeAppealAndResolution.standing_leg`)
* `below_threshold_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace DisputeAppealAndEconomicResolution

noncomputable section

theorem headline {I : Type*}
    (p : DisputeAppealAndResolution.DisputePackage I) (harm : I → ℝ)
    (hanti : ∀ i j : I, p.weights i ≤ p.weights j → harm j ≤ harm i) :
    (∀ i : I, p.weights i < p.threshold →
        ¬ ComputeGovernanceAppeals.Standing p.weights p.threshold i) ∧
      ComputeGovernanceAppeals.Standing ![3 / 5, 2 / 5] (1 / 2) 0 := by
  have h := DisputeAppealAndResolution.standing_leg p harm hanti
  exact ⟨h.1, h.2.2.2.2.1⟩


/-- NEGATIVE: at weights three fifths and two fifths with threshold
one half, holder one is below threshold and has no standing, while
holder zero does. -/
theorem below_threshold_NEGATIVE :
    ¬ ComputeGovernanceAppeals.Standing ![3 / 5, 2 / 5] (1 / 2) 1 ∧
    ComputeGovernanceAppeals.Standing ![3 / 5, 2 / 5] (1 / 2) 0 ∧
    (2 : ℝ) / 5 < 1 / 2 := by
  refine ⟨?_, ?_, by norm_num⟩ <;>
    simp [ComputeGovernanceAppeals.Standing] <;> norm_num


theorem witness_concrete :
    ∃ p : DisputeAppealAndResolution.DisputePackage (Fin 2),
      p.weights = ![3 / 5, 2 / 5] ∧ p.threshold = 1 / 2 ∧
      (∀ i : Fin 2, p.weights i < p.threshold →
        ¬ ComputeGovernanceAppeals.Standing p.weights p.threshold i) ∧
      ComputeGovernanceAppeals.Standing ![3 / 5, 2 / 5] (1 / 2) 0 := by
  set p : DisputeAppealAndResolution.DisputePackage (Fin 2) :=
    { appeal :=
        { e₁ := 1, e₂ := 1 / 2, rounds := 2,
          delayCost := fun _ => 0 },
      governance :=
        { appellant := 0, arbiter := 1, bond := 1, window := 2,
          rounds := 2 },
      waterfall :=
        { receipts := 10, supplierDue := 3, replacementDue := 2,
          ownerDue := 1 },
      resolution :=
        { assets := 10, dues := 6, ownerLoss := 1, writeOff := 0 },
      weights := ![3 / 5, 2 / 5], threshold := 1 / 2,
      liquid := fun _ => 10, filed := 0, errorValue := 5,
      disputedAmount := 6, escrowHeld := 6, recovery := 6 } with hp
  have h := headline p (fun i => -p.weights i)
    (by intro i j hij; linarith)
  refine ⟨p, ?_, ?_, h.1, h.2⟩ <;> rw [hp]

#print axioms DisputeAppealAndEconomicResolution.headline
#print axioms DisputeAppealAndEconomicResolution.below_threshold_NEGATIVE
#print axioms DisputeAppealAndEconomicResolution.witness_concrete

end

end DisputeAppealAndEconomicResolution
