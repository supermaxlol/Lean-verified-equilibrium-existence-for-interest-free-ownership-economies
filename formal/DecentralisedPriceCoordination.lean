/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DecentralisedEquilibriumImplementation

/-!
# DecentralisedPriceCoordination (Stage 1560)

TEER roadmap 1517--1616, Stage 1560: `DecentralisedPriceCoordination`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `DecentralisedEquilibriumImplementation.price_alignment_iff_and_gap` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `DecentralisedEquilibriumImplementation.price_alignment_iff_and_gap`)
* `mispriced_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace DecentralisedPriceCoordination

noncomputable section

theorem headline
    {m : DecentralisedEquilibriumImplementation.ImplementationEconomy}
    (ha : 0 < m.curvature)
    (hprice : m.price = DecentralisedEquilibriumImplementation.pigouvianPrice m) :
    DecentralisedEquilibriumImplementation.privateAlloc m =
      DecentralisedEquilibriumImplementation.socialAlloc m := by
  have h := DecentralisedEquilibriumImplementation.price_alignment_iff_and_gap ha
  exact h.2.1.mpr hprice


/-- NEGATIVE: same economy shape as the witness, with price one
below the Pigouvian price two. Private allocation exceeds the
social allocation. -/
theorem mispriced_NEGATIVE :
    ∃ m : DecentralisedEquilibriumImplementation.ImplementationEconomy,
      m.curvature = 2 ∧
      m.price <
        DecentralisedEquilibriumImplementation.pigouvianPrice m ∧
      DecentralisedEquilibriumImplementation.socialAlloc m <
        DecentralisedEquilibriumImplementation.privateAlloc m ∧
      DecentralisedEquilibriumImplementation.socialAlloc m = 4 ∧
      DecentralisedEquilibriumImplementation.privateAlloc m =
        9 / 2 := by
  set m :
      DecentralisedEquilibriumImplementation.ImplementationEconomy :=
    { benefit := 10, curvature := 2, marginalCost := 3,
      externality := 1, price := 1, agentCount := 2,
      resource := 8, endowment := 100, outsideOption := 0,
      transactionWedge := 0, perceptionError := 0 } with hm
  refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hm] <;>
    norm_num [DecentralisedEquilibriumImplementation.pigouvianPrice,
      DecentralisedEquilibriumImplementation.socialAlloc,
      DecentralisedEquilibriumImplementation.privateAlloc,
      DecentralisedEquilibriumImplementation.allocAtPrice]


theorem witness_concrete :
    ∃ m : DecentralisedEquilibriumImplementation.ImplementationEconomy,
      m.curvature = 2 ∧
      m.price =
        DecentralisedEquilibriumImplementation.pigouvianPrice m ∧
      DecentralisedEquilibriumImplementation.privateAlloc m =
        DecentralisedEquilibriumImplementation.socialAlloc m ∧
      DecentralisedEquilibriumImplementation.privateAlloc m = 4 := by
  set m :
      DecentralisedEquilibriumImplementation.ImplementationEconomy :=
    { benefit := 10, curvature := 2, marginalCost := 3,
      externality := 1, price := 2, agentCount := 2,
      resource := 8, endowment := 100, outsideOption := 0,
      transactionWedge := 0, perceptionError := 0 } with hm
  have hprice : m.price =
      DecentralisedEquilibriumImplementation.pigouvianPrice m := by
    rw [hm]
    unfold DecentralisedEquilibriumImplementation.pigouvianPrice
    norm_num
  refine ⟨m, ?_, hprice, ?_, ?_⟩
  · rw [hm]
  · exact headline (m := m) (by rw [hm]; norm_num) hprice
  · rw [hm]
    unfold DecentralisedEquilibriumImplementation.privateAlloc
      DecentralisedEquilibriumImplementation.allocAtPrice
    norm_num

#print axioms DecentralisedPriceCoordination.headline
#print axioms DecentralisedPriceCoordination.mispriced_NEGATIVE
#print axioms DecentralisedPriceCoordination.witness_concrete

end

end DecentralisedPriceCoordination
