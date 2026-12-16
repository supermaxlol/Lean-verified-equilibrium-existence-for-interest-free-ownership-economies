/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeEventStateContracts
import EventsToStates

/-!
# EventStateTransitionConsistency (Stage 1551)

TEER roadmap 1517--1616, Stage 1551: `EventStateTransitionConsistency`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `EventsToStates.state_valid` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `EventsToStates.state_valid`)
* `unreachable_paid_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace EventStateTransitionConsistency

noncomputable section

theorem headline {A K : Type*} {h : List (EscPrimitives.Event K)}
    {auth : Finset A} {k w : ℕ} {r : ℕ → A → Bool} {tf : ℕ → ℕ}
    {upholds closed : ℕ → Prop} {s : DisputeFinality.St}
    (hs : DisputeFinality.Reach (EscTransition.admRule h auth k w r tf)
      upholds closed s) :
    s.paid ⊆ s.recog := by
  have hv := EventsToStates.state_valid hs
  exact hv.1.trans hv.2.1


/-- NEGATIVE: a paid set with empty recognised and final sets is not
reachable, and paid is not contained in recognised there. The
reachability hypothesis in the headline is doing the work. -/
theorem unreachable_paid_NEGATIVE :
    ¬ (⟨∅, ∅, ∅, {7}⟩ : DisputeFinality.St).paid ⊆
        (⟨∅, ∅, ∅, {7}⟩ : DisputeFinality.St).recog ∧
    ∀ adm upholds closed : ℕ → Prop,
      ¬ DisputeFinality.Reach adm upholds closed
        (⟨∅, ∅, ∅, {7}⟩ : DisputeFinality.St) := by
  refine ⟨by simp, ?_⟩
  intro adm upholds closed hreach
  have hv := DisputeFinality.reach_inv hreach
  have hfin := hv.2.1 (show (7 : ℕ) ∈
    (⟨∅, ∅, ∅, {7}⟩ : DisputeFinality.St).paid by simp)
  simp at hfin


theorem witness_concrete :
    ∃ s : DisputeFinality.St,
      s.paid = {7} ∧ s.fin = {7} ∧ s.recog = {7} ∧
      s.paid ⊆ s.recog := by
  have hadm : EscTransition.admRule
      ([⟨7, 0, ComputeEventStateContracts.JobKind.done⟩] :
        List (EscPrimitives.Event
          ComputeEventStateContracts.JobKind))
      ({0} : Finset (Fin 1)) 1 1 (fun _ _ => true) (fun _ => 0) 7 := by
    refine ⟨⟨7, 0, ComputeEventStateContracts.JobKind.done⟩,
      by simp, rfl, ?_⟩
    unfold EvidenceAdmission.Admits EvidenceAdmission.authYes
    simp
  have hs : DisputeFinality.Reach
      (EscTransition.admRule
        ([⟨7, 0, ComputeEventStateContracts.JobKind.done⟩] :
          List (EscPrimitives.Event
            ComputeEventStateContracts.JobKind))
        ({0} : Finset (Fin 1)) 1 1 (fun _ _ => true) (fun _ => 0))
      (fun _ => True) (fun _ => True)
      (⟨{7}, {7}, ∅, {7}⟩ : DisputeFinality.St) :=
    DisputeFinality.Reach.step
      (DisputeFinality.Reach.step
        (DisputeFinality.Reach.step DisputeFinality.Reach.init
          (DisputeFinality.Step.recognise DisputeFinality.init 7 hadm
            (by simp [DisputeFinality.init])
            (by simp [DisputeFinality.init])))
        (DisputeFinality.Step.finalise ⟨{7}, ∅, ∅, ∅⟩ 7 (by simp)
          trivial))
      (DisputeFinality.Step.pay ⟨{7}, {7}, ∅, ∅⟩ 7 (by simp) (by simp))
  exact ⟨⟨{7}, {7}, ∅, {7}⟩, rfl, rfl, rfl, headline hs⟩

#print axioms EventStateTransitionConsistency.headline
#print axioms EventStateTransitionConsistency.unreachable_paid_NEGATIVE
#print axioms EventStateTransitionConsistency.witness_concrete

end

end EventStateTransitionConsistency
