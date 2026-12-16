/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CapacityReplacement

/-!
# Joint capital replacement (Stage 1534)

TEER roadmap 1517--1616, Stage 1534: `JointCapitalReplacementEquilibrium`. Integrated stage, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `JointReplacement` and `jointTotal` / `jointSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hlink_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `CapacityReplacement.gap_closed`)
* `witness_concrete` (concrete headline instance)

**Supplied:** sector stocks and replacements.
**Derived:** joint total, slack over joint due, NEGATIVE.


**Built on.** `CapacityReplacement.gap_closed`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim sectors replace simultaneously in practice. Witness numbers are stated numbers, not measurements.
-/

namespace JointCapitalReplacementEquilibrium

noncomputable section

structure JointReplacement where
  /-- sector one stock. -/
  sectorOneStock : ℝ
  /-- sector two stock. -/
  sectorTwoStock : ℝ
  /-- sector one replacement. -/
  sectorOneReplacement : ℝ
  /-- sector two replacement. -/
  sectorTwoReplacement : ℝ
  /-- shared inputs. -/
  sharedInputs : ℝ
  /-- joint replacement due. -/
  jointDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def jointTotal (a : JointReplacement) : ℝ :=
  a.sectorOneStock + a.sectorTwoStock + a.sectorOneReplacement + a.sectorTwoReplacement + a.sharedInputs

/-- Aggregate minus the final due quantity. -/
def jointSlack (a : JointReplacement) : ℝ :=
  jointTotal a - a.jointDue

theorem total_eq (a : JointReplacement) :
    jointTotal a = a.sectorOneStock + a.sectorTwoStock + a.sectorOneReplacement + a.sectorTwoReplacement + a.sharedInputs := rfl

theorem slack_pos_iff (a : JointReplacement) :
    0 < jointSlack a ↔ a.jointDue < jointTotal a := by
  unfold jointSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : JointReplacement)
    (h : a.jointDue ≤ jointTotal a) : 0 ≤ jointSlack a := by
  unfold jointSlack; linarith

/-- NEGATIVE: same depreciation rate and ledger, with `hlink`
dropped. The capital path at initial stock `50` is `50` while the
ledger total is `100`, and the slack identity fails. -/
theorem hlink_drop_NEGATIVE :
    (1 / 2 : ℝ) ≠ 0 ∧
      ¬ jointTotal ⟨20, 20, 20, 20, 20, 40⟩ =
        CapacityReplacement.K (1 / 2) 25 50 0 ∧
      ¬ jointSlack ⟨20, 20, 20, 20, 20, 40⟩ =
        25 / (1 / 2) + (1 - 1 / 2) ^ 0 * (50 - 25 / (1 / 2)) -
          (⟨20, 20, 20, 20, 20, 40⟩ : JointReplacement).jointDue := by
  refine ⟨by norm_num, by norm_num [jointTotal,
    CapacityReplacement.K], ?_⟩
  norm_num [jointSlack, jointTotal]

theorem headline {δ : ℝ} (a : JointReplacement) (hδ : δ ≠ 0)
    (I K0 : ℝ) (t : ℕ)
    (hlink : jointTotal a = CapacityReplacement.K δ I K0 t) :
    jointSlack a = I / δ + (1 - δ) ^ t * (K0 - I / δ) - a.jointDue := by
  have h := CapacityReplacement.gap_closed hδ I K0 t
  unfold jointSlack
  linarith

theorem witness_concrete :
    (1 / 2 : ℝ) ≠ 0 ∧
      jointTotal ⟨20, 20, 20, 20, 20, 40⟩ =
        CapacityReplacement.K (1 / 2) 25 100 0 ∧
      jointSlack ⟨20, 20, 20, 20, 20, 40⟩ =
        25 / (1 / 2) + (1 - 1 / 2) ^ 0 * (100 - 25 / (1 / 2)) -
          (⟨20, 20, 20, 20, 20, 40⟩ : JointReplacement).jointDue := by
  have hlink : jointTotal ⟨20, 20, 20, 20, 20, 40⟩ =
      CapacityReplacement.K (1 / 2) 25 100 0 := by
    norm_num [jointTotal, CapacityReplacement.K]
  exact ⟨by norm_num, hlink,
    headline (δ := 1 / 2) _ (by norm_num) 25 100 0 hlink⟩

end

end JointCapitalReplacementEquilibrium

#print axioms JointCapitalReplacementEquilibrium.JointReplacement
#print axioms JointCapitalReplacementEquilibrium.jointTotal
#print axioms JointCapitalReplacementEquilibrium.jointSlack
#print axioms JointCapitalReplacementEquilibrium.total_eq
#print axioms JointCapitalReplacementEquilibrium.slack_pos_iff
#print axioms JointCapitalReplacementEquilibrium.slack_nonneg_of_due_le_total
#print axioms JointCapitalReplacementEquilibrium.hlink_drop_NEGATIVE
#print axioms JointCapitalReplacementEquilibrium.headline
#print axioms JointCapitalReplacementEquilibrium.witness_concrete
