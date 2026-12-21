/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import AdversarialEvidenceGE
import StakeSlash
import SidePayments
import PivotalAttester

/-!
# Collusion, manipulation and withholding (Stage 1054)

* `skeptical_default_discloses`: if a reader treats withheld evidence as the lowest value among
  those who withhold, no withholder does better than by disclosing.
* `unravels`: and if those who withhold do not all hold the same value, someone among them does
  strictly better by disclosing. Withholding unravels.
* `favourable_default_withholds` (NEGATIVE): if the default verdict on withholding is above a
  holder's true value, that holder gains by withholding.

Built on earlier stages: Stage 855's `unchallenged_collusion_persists` (`collusion_855`) and
`bribery_breaks_under_low_stake` (`low_stake_855`): without a challenge, collusion persists,
and low stakes let bribes through. Its `integrated_collusion_proof_equilibrium` (`collusion_proof_855`): with high enough stakes the
integrated equilibrium resists collusion. Stage 541's `collusive_equilibrium` (`collusive_541`).
Stage 560's `side_payments` (`side_payments_560`). Stage 547's `truth_fails` (`pivotal_547`).

**Not claimed here.** Detection of collusion. The results say when it pays, not how it is found.
-/

namespace CollusionWithholding

open scoped Classical

theorem skeptical_default_discloses (W : Finset ℝ) (hne : W.Nonempty) {w : ℝ} (hw : w ∈ W) :
    W.min' hne ≤ w := W.min'_le w hw

theorem unravels (W : Finset ℝ) (hne : W.Nonempty) {a b : ℝ} (ha : a ∈ W) (hb : b ∈ W)
    (hab : a ≠ b) : ∃ w ∈ W, W.min' hne < w := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨b, hb, lt_of_le_of_lt (W.min'_le a ha) h⟩
  · exact ⟨a, ha, lt_of_le_of_lt (W.min'_le b hb) h⟩

/-- The gain from withholding is the default minus the true value. -/
theorem favourable_default_withholds {v d : ℝ} (h : v < d) : 0 < d - v := sub_pos.mpr h

/-- Stage 855: without a challenge, collusion persists. -/
alias collusion_855 := AdversarialEvidenceGE.unchallenged_collusion_persists
/-- Stage 855: low stakes let bribes through. -/
alias low_stake_855 := AdversarialEvidenceGE.bribery_breaks_under_low_stake
/-- Stage 855: the integrated equilibrium resists collusion when stakes are high enough. -/
alias collusion_proof_855 := AdversarialEvidenceGE.integrated_collusion_proof_equilibrium
/-- Stage 541: a collusive equilibrium exists without challenge. -/
alias collusive_541 := StakeSlash.collusive_equilibrium
/-- Stage 560: side payments within a deviating group. -/
alias side_payments_560 := SidePayments.side_payments
/-- Stage 547: a pivotal attester need not tell the truth. -/
alias pivotal_547 := PivotalAttester.truth_fails

/-- Composition (fix-brief alias round, PARTIAL integration):
`favourable_default_withholds` composed with Stage 547's `truth_fails` (`pivotal_547`),
applied in the proof, not merely cited. The Stage 855, 541 and 560 aliases remain not
used in proofs. -/
theorem withholds_pivotal_composition {A : Type*} [Fintype A] {v d R S g : ℝ}
    (h : v < d) (hg : g < 0) (a : A) :
    0 < d - v ∧
      StakeSlash.pay R S g (Fintype.card A) (fun _ => true) a <
        StakeSlash.pay R S g (Fintype.card A) (Function.update (fun _ => true) a false) a :=
  ⟨favourable_default_withholds h, pivotal_547 hg a⟩

/-- Witness for `withholds_pivotal_composition` at `v = 1`, `d = 3`, `R = S = 1`,
`g = -1`, one attester; hypotheses checked and the composition applied. -/
theorem withholds_pivotal_composition_witness :
    (1 : ℝ) < 3 ∧ (-1 : ℝ) < 0 ∧ 0 < (3 : ℝ) - 1 ∧
      StakeSlash.pay 1 1 (-1) (Fintype.card (Fin 1)) (fun _ : Fin 1 => true) (0 : Fin 1) <
        StakeSlash.pay 1 1 (-1) (Fintype.card (Fin 1))
          (Function.update (fun _ : Fin 1 => true) (0 : Fin 1) false) (0 : Fin 1) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have e : Function.update (fun _ : Fin 1 => true) (0 : Fin 1) false =
      @Function.update (Fin 1) (fun _ => Bool)
        (fun x y => Classical.propDecidable (x = y)) (fun _ : Fin 1 => true) 0 false := by
    funext x
    by_cases hx : x = 0 <;> simp [Function.update, hx]
  rw [e]
  exact withholds_pivotal_composition (A := Fin 1) (v := 1) (d := 3) (R := 1) (S := 1)
    (g := -1) (by norm_num) (by norm_num) (0 : Fin 1)

/-- NEGATIVE for `withholds_pivotal_composition`: dropping the named hypothesis `h`
(`v < d`) in the same model breaks the withholding gain: at `v = 3`, `d = 1` the gain
`d - v` is not positive. -/
theorem withholds_pivotal_composition_NEGATIVE :
    ¬ ∀ v d g : ℝ, g < 0 →
      0 < d - v ∧
        StakeSlash.pay 1 1 g (Fintype.card (Fin 1)) (fun _ : Fin 1 => true) (0 : Fin 1) <
          StakeSlash.pay 1 1 g (Fintype.card (Fin 1))
            (Function.update (fun _ : Fin 1 => true) (0 : Fin 1) false) (0 : Fin 1) := by
  intro h
  have h1 := (h 3 1 (-1) (by norm_num)).1
  norm_num at h1

end CollusionWithholding

#print axioms CollusionWithholding.skeptical_default_discloses
#print axioms CollusionWithholding.unravels
#print axioms CollusionWithholding.favourable_default_withholds
#print axioms CollusionWithholding.collusion_855
#print axioms CollusionWithholding.low_stake_855
#print axioms CollusionWithholding.collusion_proof_855
#print axioms CollusionWithholding.collusive_541
#print axioms CollusionWithholding.side_payments_560
#print axioms CollusionWithholding.pivotal_547
#print axioms CollusionWithholding.withholds_pivotal_composition
#print axioms CollusionWithholding.withholds_pivotal_composition_witness
#print axioms CollusionWithholding.withholds_pivotal_composition_NEGATIVE
