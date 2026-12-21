/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DisputeFinality
import RecognitionTransitions
import QuorumConsistency
import EscTransition

/-!
# Safety and consistency of evidence-dependent transitions (Stage 1057)

* `invariant_reach`: in any transition system, a property that holds at the start and is kept
  by every step holds at every reachable state.
* `safety_1068`: in the dispute system of Stage 1068, at every reachable state paid lies inside
  final, final inside recognised, and nothing reversed is final. This is `invariant_reach` for
  that system.

Built on earlier stages: Stage 1063's `reach_nodup` (`no_double_recognition_1063`): no event
is recognised twice. Stage 539's `no_contradiction` (`consistency_539`). Stage 1069's
`esc_transition` (`esc_1069`): every payment traces to admissible, final evidence.

**Not claimed here.** Liveness: that a valid claim is eventually paid.
-/

namespace EvidenceSafety

open scoped Classical

/-- Reachability in a transition system. -/
inductive Reach {σ : Type*} (init : σ) (step : σ → σ → Prop) : σ → Prop
  | start : Reach init step init
  | next {s t} : Reach init step s → step s t → Reach init step t

theorem invariant_reach {σ : Type*} {init : σ} {step : σ → σ → Prop} {I : σ → Prop}
    (h0 : I init) (hstep : ∀ s t, I s → step s t → I t) {s : σ} (hs : Reach init step s) : I s := by
  induction hs with
  | start => exact h0
  | next _ hst ih => exact hstep _ _ ih hst

/-- Stage 1068: the dispute invariant holds at every reachable state. -/
alias safety_1068 := DisputeFinality.reach_inv
/-- Stage 1063: no event is recognised twice. -/
alias no_double_recognition_1063 := RecognitionTransitions.reach_nodup
/-- Stage 539: no contradictory recognitions. -/
alias consistency_539 := QuorumConsistency.no_contradiction
/-- Stage 1069: the ESC transition theorem. -/
alias esc_1069 := EscTransition.esc_transition

/-- Composition (fix-brief alias round, PARTIAL integration): `invariant_reach` composed
with Stage 539's `no_contradiction` (`consistency_539`), applied in the proof, not
merely cited. `safety_1068`, `no_double_recognition_1063` and `esc_1069` remain aliases
not used in proofs. -/
theorem invariant_consistency_composition {σ : Type*} {init : σ} {step : σ → σ → Prop}
    {I : σ → Prop} (h0 : I init) (hstep : ∀ s t, I s → step s t → I t) {s : σ}
    (hs : Reach init step s) {A : Type*} [Fintype A] {k f : ℕ} {y no : A → Bool}
    (heq : (QuorumConsistency.Y y ∩ QuorumConsistency.N no).card ≤ f)
    (hk : Fintype.card A + f < 2 * k) :
    I s ∧ ¬ (k ≤ (QuorumConsistency.Y y).card ∧ k ≤ (QuorumConsistency.N no).card) :=
  ⟨invariant_reach h0 hstep hs, consistency_539 heq hk⟩

/-- Witness for `invariant_consistency_composition`: the trivial invariant at the start
state, and three attesters with threshold `2`, reports `![true, true, false]` against
`![false, false, true]`; hypotheses checked and the composition applied. -/
theorem invariant_consistency_composition_witness :
    (QuorumConsistency.Y ![true, true, false] ∩
        QuorumConsistency.N ![false, false, true]).card ≤ 0 ∧
      Fintype.card (Fin 3) + 0 < 2 * 2 ∧ True ∧
      ¬ (2 ≤ (QuorumConsistency.Y ![true, true, false]).card ∧
        2 ≤ (QuorumConsistency.N ![false, false, true]).card) := by
  refine ⟨by decide, by norm_num, ?_⟩
  refine invariant_consistency_composition (σ := ℕ) (init := 0)
    (step := fun _ _ : ℕ => True) (I := fun _ : ℕ => True) (s := 0)
    (A := Fin 3) (k := 2) (f := 0) (y := ![true, true, false])
    (no := ![false, false, true]) trivial (fun _ _ _ _ => trivial)
    Reach.start ?_ (by norm_num)
  rw [Nat.le_zero, Finset.card_eq_zero]
  ext x
  fin_cases x <;> simp [QuorumConsistency.Y, QuorumConsistency.N]

/-- NEGATIVE for `invariant_consistency_composition`: dropping the named hypothesis
`hk` (`Fintype.card A + f < 2 * k`) breaks the consistency conclusion: with three
attesters, threshold `1` and no equivocation, one yes and one no both reach the
threshold. -/
theorem invariant_consistency_composition_NEGATIVE :
    (QuorumConsistency.Y ![true, false, false] ∩
        QuorumConsistency.N ![false, true, false]).card ≤ 0 ∧
      1 ≤ (QuorumConsistency.Y ![true, false, false]).card ∧
      1 ≤ (QuorumConsistency.N ![false, true, false]).card := by
  refine ⟨by decide, by decide, by decide⟩

end EvidenceSafety

#print axioms EvidenceSafety.invariant_reach
#print axioms EvidenceSafety.safety_1068
#print axioms EvidenceSafety.no_double_recognition_1063
#print axioms EvidenceSafety.consistency_539
#print axioms EvidenceSafety.esc_1069
#print axioms EvidenceSafety.invariant_consistency_composition
#print axioms EvidenceSafety.invariant_consistency_composition_witness
#print axioms EvidenceSafety.invariant_consistency_composition_NEGATIVE
