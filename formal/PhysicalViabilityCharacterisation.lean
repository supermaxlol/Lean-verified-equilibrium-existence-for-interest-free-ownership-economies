/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ViabilityForever

/-!
# Physical viability characterisation (Stage 1536)

TEER roadmap 1517--1616, Stage 1536: `PhysicalViabilityCharacterisation`. Integrated stage, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `ViabilityLedger` and `viabilityTotal` / `viabilitySlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hall_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `ViabilityForever.reserve_criterion`)
* `witness_concrete` (concrete headline instance)

**Supplied:** physical buffers by type.
**Derived:** buffer total, slack over shock, NEGATIVE.


**Built on.** `ViabilityForever.reserve_criterion`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** physical viability alone is not reproductive viability. Witness numbers are stated numbers, not measurements.
-/

namespace PhysicalViabilityCharacterisation

noncomputable section

structure ViabilityLedger where
  /-- physical buffer. -/
  physicalBuffer : ℝ
  /-- replacement buffer. -/
  replacementBuffer : ℝ
  /-- input buffer. -/
  inputBuffer : ℝ
  /-- energy buffer. -/
  energyBuffer : ℝ
  /-- maintenance buffer. -/
  maintenanceBuffer : ℝ
  /-- shock due. -/
  shockDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def viabilityTotal (a : ViabilityLedger) : ℝ :=
  a.physicalBuffer + a.replacementBuffer + a.inputBuffer + a.energyBuffer + a.maintenanceBuffer

/-- Aggregate minus the final due quantity. -/
def viabilitySlack (a : ViabilityLedger) : ℝ :=
  viabilityTotal a - a.shockDue

theorem total_eq (a : ViabilityLedger) :
    viabilityTotal a = a.physicalBuffer + a.replacementBuffer + a.inputBuffer + a.energyBuffer + a.maintenanceBuffer := rfl

theorem slack_pos_iff (a : ViabilityLedger) :
    0 < viabilitySlack a ↔ a.shockDue < viabilityTotal a := by
  unfold viabilitySlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : ViabilityLedger)
    (h : a.shockDue ≤ viabilityTotal a) : 0 ≤ viabilitySlack a := by
  unfold viabilitySlack; linarith

/-- NEGATIVE: same ledger, with `hall` dropped. The constant flow
`-100` breaks the cumulative reserve condition at date `1`, and
the prefix deficits are unbounded, so the headline conjunction
fails. -/
theorem hall_drop_NEGATIVE :
    ¬ (∀ t, 0 ≤ viabilityTotal ⟨10, 10, 10, 10, 10, 40⟩ +
        ∑ s ∈ Finset.range t, (fun _ => (-100 : ℝ)) s) ∧
      ¬ (BddAbove (Set.range fun t =>
          -(∑ s ∈ Finset.range t, (fun _ => (-100 : ℝ)) s)) ∧
        ViabilityForever.prefixDeficit (fun _ => (-100 : ℝ)) ≤
          viabilityTotal ⟨10, 10, 10, 10, 10, 40⟩) := by
  refine ⟨?_, ?_⟩
  · intro hall
    have h := hall 1
    norm_num [viabilityTotal, Finset.sum_range_succ] at h
  · rintro ⟨hbdd, -⟩
    obtain ⟨B, hB⟩ := hbdd
    obtain ⟨t, ht⟩ := exists_nat_gt (B / 100)
    have hle := hB ⟨t, rfl⟩
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    linarith

theorem headline (a : ViabilityLedger) (f : ℕ → ℝ)
    (hall : ∀ t, 0 ≤ viabilityTotal a + ∑ s ∈ Finset.range t, f s) :
    BddAbove (Set.range fun t => -(∑ s ∈ Finset.range t, f s)) ∧
      ViabilityForever.prefixDeficit f ≤ viabilityTotal a :=
  (ViabilityForever.reserve_criterion f (viabilityTotal a)).mp hall

theorem witness_concrete :
    (∀ t, 0 ≤ viabilityTotal ⟨10, 10, 10, 10, 10, 40⟩ +
        ∑ s ∈ Finset.range t, (fun _ => (0 : ℝ)) s) ∧
      BddAbove (Set.range fun t =>
          -(∑ s ∈ Finset.range t, (fun _ => (0 : ℝ)) s)) ∧
      ViabilityForever.prefixDeficit (fun _ => (0 : ℝ)) ≤
        viabilityTotal ⟨10, 10, 10, 10, 10, 40⟩ := by
  have hall : ∀ t, 0 ≤ viabilityTotal ⟨10, 10, 10, 10, 10, 40⟩ +
      ∑ s ∈ Finset.range t, (fun _ => (0 : ℝ)) s := by
    intro t
    simp [viabilityTotal]
    norm_num
  exact ⟨hall, headline _ (fun _ => 0) hall⟩

end

end PhysicalViabilityCharacterisation

#print axioms PhysicalViabilityCharacterisation.ViabilityLedger
#print axioms PhysicalViabilityCharacterisation.viabilityTotal
#print axioms PhysicalViabilityCharacterisation.viabilitySlack
#print axioms PhysicalViabilityCharacterisation.total_eq
#print axioms PhysicalViabilityCharacterisation.slack_pos_iff
#print axioms PhysicalViabilityCharacterisation.slack_nonneg_of_due_le_total
#print axioms PhysicalViabilityCharacterisation.hall_drop_NEGATIVE
#print axioms PhysicalViabilityCharacterisation.headline
#print axioms PhysicalViabilityCharacterisation.witness_concrete
