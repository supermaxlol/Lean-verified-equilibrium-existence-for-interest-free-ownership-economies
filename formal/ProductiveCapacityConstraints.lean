/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CapacityReplacement

/-!
# Productive capacity constraints (Stage 1529)

TEER roadmap 1517--1616, Stage 1529: `ProductiveCapacityConstraints`. Integrated stage, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `CapacityLedger` and `capacityTotal` / `capacitySlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hK0_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `CapacityReplacement.no_replacement_decays`)
* `witness_concrete` (concrete headline instance)

**Supplied:** capacity totals by constraint.
**Derived:** capacity total, slack over demand, NEGATIVE.


**Built on.** `CapacityReplacement.no_replacement_decays`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim constraints bind in any real plant. Witness numbers are stated numbers, not measurements.
-/

namespace ProductiveCapacityConstraints

noncomputable section

structure CapacityLedger where
  /-- installed capacity. -/
  installedCapacity : ℝ
  /-- utilised capacity. -/
  utilisedCapacity : ℝ
  /-- labour capacity. -/
  labourCapacity : ℝ
  /-- energy capacity. -/
  energyCapacity : ℝ
  /-- maintenance capacity. -/
  maintenanceCapacity : ℝ
  /-- demand due. -/
  demandDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def capacityTotal (a : CapacityLedger) : ℝ :=
  a.installedCapacity + a.utilisedCapacity + a.labourCapacity + a.energyCapacity + a.maintenanceCapacity

/-- Aggregate minus the final due quantity. -/
def capacitySlack (a : CapacityLedger) : ℝ :=
  capacityTotal a - a.demandDue

theorem total_eq (a : CapacityLedger) :
    capacityTotal a = a.installedCapacity + a.utilisedCapacity + a.labourCapacity + a.energyCapacity + a.maintenanceCapacity := rfl

theorem slack_pos_iff (a : CapacityLedger) :
    0 < capacitySlack a ↔ a.demandDue < capacityTotal a := by
  unfold capacitySlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : CapacityLedger)
    (h : a.demandDue ≤ capacityTotal a) : 0 ≤ capacitySlack a := by
  unfold capacitySlack; linarith

/-- NEGATIVE: same depreciation rate and same link, with `hK0`
dropped. Initial capital is `-100`, the linked total is `-50`, and
the decay bound fails. -/
theorem hK0_drop_NEGATIVE :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ ¬ 0 < (-100 : ℝ) ∧
      capacityTotal ⟨-50, 0, 0, 0, 0, 0⟩ =
        CapacityReplacement.K (1 / 2) 0 (-100) (0 + 1) ∧
      ¬ capacitySlack ⟨-50, 0, 0, 0, 0, 0⟩ <
        CapacityReplacement.K (1 / 2) 0 (-100) 0 -
          (⟨-50, 0, 0, 0, 0, 0⟩ : CapacityLedger).demandDue := by
  refine ⟨by norm_num, by norm_num, by norm_num,
    by norm_num [capacityTotal, CapacityReplacement.K], ?_⟩
  norm_num [capacitySlack, capacityTotal, CapacityReplacement.K]

theorem headline {δ K0 : ℝ} (a : CapacityLedger)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK0 : 0 < K0) (t : ℕ)
    (hlink : capacityTotal a = CapacityReplacement.K δ 0 K0 (t + 1)) :
    capacitySlack a < CapacityReplacement.K δ 0 K0 t - a.demandDue := by
  have h := CapacityReplacement.no_replacement_decays hδ0 hδ1 hK0 t
  unfold capacitySlack
  linarith

theorem witness_concrete :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ 0 < (100 : ℝ) ∧
      capacityTotal ⟨10, 10, 10, 10, 10, 40⟩ =
        CapacityReplacement.K (1 / 2) 0 100 (0 + 1) ∧
      capacitySlack ⟨10, 10, 10, 10, 10, 40⟩ <
        CapacityReplacement.K (1 / 2) 0 100 0 -
          (⟨10, 10, 10, 10, 10, 40⟩ : CapacityLedger).demandDue := by
  have hlink : capacityTotal ⟨10, 10, 10, 10, 10, 40⟩ =
      CapacityReplacement.K (1 / 2) 0 100 (0 + 1) := by
    norm_num [capacityTotal, CapacityReplacement.K]
  exact ⟨by norm_num, by norm_num, by norm_num, hlink,
    headline (δ := 1 / 2) (K0 := 100) _ (by norm_num) (by norm_num)
      (by norm_num) 0 hlink⟩

end

end ProductiveCapacityConstraints

#print axioms ProductiveCapacityConstraints.CapacityLedger
#print axioms ProductiveCapacityConstraints.capacityTotal
#print axioms ProductiveCapacityConstraints.capacitySlack
#print axioms ProductiveCapacityConstraints.total_eq
#print axioms ProductiveCapacityConstraints.slack_pos_iff
#print axioms ProductiveCapacityConstraints.slack_nonneg_of_due_le_total
#print axioms ProductiveCapacityConstraints.hK0_drop_NEGATIVE
#print axioms ProductiveCapacityConstraints.headline
#print axioms ProductiveCapacityConstraints.witness_concrete
