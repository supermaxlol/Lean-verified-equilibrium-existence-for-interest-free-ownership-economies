/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import JointProduction

/-!
# Two-sector production technology (Stage 1527)

TEER roadmap 1517--1616, Stage 1527: `TwoSectorProductionTechnology`. Integrated stage, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `SectorTechnology` and `technologyTotal` / `technologySlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hlink_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `JointProduction.supply_optimal`)
* `witness_concrete` (concrete headline instance)

**Supplied:** sector outputs and inputs.
**Derived:** output total, slack over input cost, NEGATIVE.


**Built on.** `JointProduction.supply_optimal`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim technology is Cobb-Douglas or estimated. Witness numbers are stated numbers, not measurements.
-/

namespace TwoSectorProductionTechnology

noncomputable section

structure SectorTechnology where
  /-- capital-goods output. -/
  capitalSectorOutput : ℝ
  /-- consumption-goods output. -/
  consumptionSectorOutput : ℝ
  /-- capital input used. -/
  capitalInput : ℝ
  /-- labour input used. -/
  labourInput : ℝ
  /-- intermediate input used. -/
  intermediateInput : ℝ
  /-- input cost due. -/
  inputCostDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def technologyTotal (a : SectorTechnology) : ℝ :=
  a.capitalSectorOutput + a.consumptionSectorOutput + a.capitalInput + a.labourInput + a.intermediateInput

/-- Aggregate minus the final due quantity. -/
def technologySlack (a : SectorTechnology) : ℝ :=
  technologyTotal a - a.inputCostDue

theorem total_eq (a : SectorTechnology) :
    technologyTotal a = a.capitalSectorOutput + a.consumptionSectorOutput + a.capitalInput + a.labourInput + a.intermediateInput := rfl

theorem slack_pos_iff (a : SectorTechnology) :
    0 < technologySlack a ↔ a.inputCostDue < technologyTotal a := by
  unfold technologySlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : SectorTechnology)
    (h : a.inputCostDue ≤ technologyTotal a) : 0 ≤ technologySlack a := by
  unfold technologySlack; linarith

/-- NEGATIVE: same positive parameters and ledger, with `hlink`
dropped. Supply at capacity `50` is `50` while the ledger total is
`80`, and the headline bound fails. -/
theorem hlink_drop_NEGATIVE :
    0 < (1 : ℝ) ∧ 0 < (50 : ℝ) ∧ 0 < (80 : ℝ) ∧
      ¬ technologyTotal ⟨30, 20, 10, 10, 10, 70⟩ =
        JointProduction.supplyAt 1 50 80 ∧
      ¬ technologySlack ⟨30, 20, 10, 10, 10, 70⟩ ≤
        50 - (⟨30, 20, 10, 10, 10, 70⟩ : SectorTechnology).inputCostDue := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [technologyTotal, JointProduction.supplyAt]
  · norm_num [technologySlack, technologyTotal]

theorem headline {θ K q : ℝ} (a : SectorTechnology)
    (hθ : 0 < θ) (hK : 0 < K) (hq : 0 < q)
    (hlink : technologyTotal a = JointProduction.supplyAt θ K q) :
    technologySlack a ≤ K - a.inputCostDue := by
  have h := JointProduction.supply_optimal hθ hK hq
  have hle : JointProduction.supplyAt θ K q ≤ K := (Set.mem_Icc.mp h.1).2
  unfold technologySlack
  linarith

theorem witness_concrete :
    0 < (1 : ℝ) ∧ 0 < (100 : ℝ) ∧ 0 < (80 : ℝ) ∧
      technologyTotal ⟨30, 20, 10, 10, 10, 70⟩ =
        JointProduction.supplyAt 1 100 80 ∧
      technologySlack ⟨30, 20, 10, 10, 10, 70⟩ ≤
        100 - (⟨30, 20, 10, 10, 10, 70⟩ : SectorTechnology).inputCostDue := by
  have hlink : technologyTotal ⟨30, 20, 10, 10, 10, 70⟩ =
      JointProduction.supplyAt 1 100 80 := by
    norm_num [technologyTotal, JointProduction.supplyAt]
  exact ⟨by norm_num, by norm_num, by norm_num, hlink,
    headline (θ := 1) (K := 100) (q := 80) _ (by norm_num) (by norm_num)
      (by norm_num) hlink⟩

end

end TwoSectorProductionTechnology

#print axioms TwoSectorProductionTechnology.SectorTechnology
#print axioms TwoSectorProductionTechnology.technologyTotal
#print axioms TwoSectorProductionTechnology.technologySlack
#print axioms TwoSectorProductionTechnology.total_eq
#print axioms TwoSectorProductionTechnology.slack_pos_iff
#print axioms TwoSectorProductionTechnology.slack_nonneg_of_due_le_total
#print axioms TwoSectorProductionTechnology.hlink_drop_NEGATIVE
#print axioms TwoSectorProductionTechnology.headline
#print axioms TwoSectorProductionTechnology.witness_concrete
