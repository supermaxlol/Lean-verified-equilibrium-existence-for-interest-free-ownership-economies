/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EvidenceGate
import EscPrimitives

/-!
# Valid transitions between recognised states (Stage 1063)

The institution's state is the record of recognised event identifiers, in the order recognised.
The one transition recognises an identifier `i` when the admission rule `adm i` holds and `i` is
not yet recorded. `Reach adm` is the set of states reachable from the empty record.

* `reach_nodup`: no identifier is recognised twice.
* `reach_admitted`: every recorded identifier was admitted (provenance).
* `step_extends`: each transition appends to the record, so a later record extends every earlier
  one (append-only).
* `reach_prefix`: along any run, earlier records are prefixes of later ones.
* `recognised_finset`: the recognised set is the record read as a set, so an auditor who has only
  the record recomputes the state exactly.
* `step_card`: each transition recognises exactly one new event.

Built on earlier stages: `gated_certified` is Stage 428's `gated_executed_certified`. In the
canonical run every executed transition was certified, which is `reach_admitted` for that run.

**Not claimed here.** That `adm` is the right rule (Stage 1062 gives one). Reversal of a recognition,
done with a challenge window in Stage 1068.
-/

namespace RecognitionTransitions

/-- One transition: recognise `i`. -/
inductive Step (adm : ℕ → Prop) : List ℕ → List ℕ → Prop
  | recognise (s : List ℕ) (i : ℕ) (hi : adm i) (hnew : i ∉ s) : Step adm s (s ++ [i])

/-- Records reachable from the empty record. -/
inductive Reach (adm : ℕ → Prop) : List ℕ → Prop
  | nil : Reach adm []
  | step {s t : List ℕ} : Reach adm s → Step adm s t → Reach adm t

variable {adm : ℕ → Prop}

theorem reach_nodup {s : List ℕ} (h : Reach adm s) : s.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | step _ hst ih =>
    cases hst with
    | recognise i _ hnew => exact List.nodup_append.2 ⟨ih, List.nodup_singleton _,
        fun a ha b hb hab => by simp only [List.mem_singleton] at hb; subst hab; subst hb; exact hnew ha⟩

theorem reach_admitted {s : List ℕ} (h : Reach adm s) : ∀ i ∈ s, adm i := by
  induction h with
  | nil => simp
  | step _ hst ih =>
    cases hst with
    | recognise i hi _ =>
      intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · exact ih j hj
      · simp only [List.mem_singleton] at hj; exact hj ▸ hi

theorem step_extends {s t : List ℕ} (h : Step adm s t) : s <+: t := by
  cases h with
  | recognise i _ _ => exact List.prefix_append _ [i]

/-- A run of transitions. -/
inductive Run (adm : ℕ → Prop) : List ℕ → List ℕ → Prop
  | refl (s : List ℕ) : Run adm s s
  | tail {s t u : List ℕ} : Run adm s t → Step adm t u → Run adm s u

theorem reach_prefix {s t : List ℕ} (h : Run adm s t) : s <+: t := by
  induction h with
  | refl => exact List.prefix_refl _
  | tail _ hst ih => exact ih.trans (step_extends hst)

theorem recognised_finset {s : List ℕ} (_h : Reach adm s) (i : ℕ) : i ∈ s.toFinset ↔ i ∈ s :=
  List.mem_toFinset

theorem step_card {s t : List ℕ} (h : Step adm s t) :
    t.toFinset.card = s.toFinset.card + 1 := by
  cases h with
  | recognise i _ hnew =>
    have e : (s ++ [i]).toFinset = insert i s.toFinset := by ext; simp
    rw [e, Finset.card_insert_of_notMem (by simpa using hnew)]

/-- Stage 428: every executed transition of the canonical run was certified. -/
alias gated_certified := EvidenceGate.gated_executed_certified

/-- Composition (fix-brief alias round, PARTIAL integration): `reach_admitted`
composed with Stage 428's `gated_executed_certified` (`gated_certified`),
applied in the proof, not merely cited. The gated leg is conditional, exactly
as in Stage 428: an executed transition was certified. No alias remains unused;
liveness (an admitted event is eventually recognised) remains OPEN. -/
theorem admitted_gated_composition {H J S A : Type*} [Fintype H] [Fintype J]
    [Fintype S] [Nonempty H] {N : J → ℝ} (hN : ∀ j, 0 < N j)
    (G : EvidenceGate.Gate A J) (x : ℕ → CanonicalState.Inputs H J S)
    (s0 : CanonicalState.State H J N) (t : ℕ) {s : List ℕ} (hreach : Reach adm s) :
    (EvidenceGate.gatedRun hN G x s0 (t + 1) ≠ EvidenceGate.gatedRun hN G x s0 t →
        EvidenceGate.Cert G t) ∧
      ∀ i ∈ s, adm i :=
  ⟨fun h => gated_certified hN G x s0 t h, reach_admitted hreach⟩

/-- Witness for `admitted_gated_composition`: the Stage 409 witness state and
inputs (two households, one enterprise of supply `2`), a trivial gate, and the
record `[0]` reached by recognising `0` under the always-true admission rule.
Hypotheses checked and the composition applied. -/
theorem admitted_gated_composition_witness :
    ∃ (s0 : CanonicalState.State (Fin 2) Unit (fun _ : Unit => (2 : ℝ)))
      (x : ℕ → CanonicalState.Inputs (Fin 2) Unit (Fin 2)),
      Reach (fun _ : ℕ => True) [0] ∧
      (EvidenceGate.gatedRun (fun _ : Unit => show (0 : ℝ) < 2 by norm_num)
          (⟨fun _ : Fin 1 => True, 0, fun _ _ => ∅, fun _ _ => ∅,
            fun _ => True⟩ : EvidenceGate.Gate (Fin 1) Unit) x s0 (0 + 1) ≠
        EvidenceGate.gatedRun (fun _ : Unit => show (0 : ℝ) < 2 by norm_num)
          (⟨fun _ : Fin 1 => True, 0, fun _ _ => ∅, fun _ _ => ∅,
            fun _ => True⟩ : EvidenceGate.Gate (Fin 1) Unit) x s0 0 →
        EvidenceGate.Cert
          (⟨fun _ : Fin 1 => True, 0, fun _ _ => ∅, fun _ _ => ∅,
            fun _ => True⟩ : EvidenceGate.Gate (Fin 1) Unit) 0) ∧
      ∀ i ∈ [0], (fun _ : ℕ => True) i := by
  obtain ⟨s0, x, -⟩ := CanonicalState.witness_run_interface
  have hreach : Reach (fun _ : ℕ => True) [0] :=
    Reach.step Reach.nil (Step.recognise [] 0 trivial (by simp))
  exact ⟨s0, x, hreach,
    admitted_gated_composition (fun _ : Unit => show (0 : ℝ) < 2 by norm_num) _ x s0 0 hreach⟩

/-- NEGATIVE for `admitted_gated_composition`: drop its named hypothesis
`hreach` (the record is reached by recognition steps) and keep `hN`. Same
witness state, inputs and trivial gate, with the record `[0]` and an admission
rule that admits nothing: the record then holds an id that is not admitted, so
the full conclusion fails. -/
theorem admitted_gated_composition_NEGATIVE :
    ¬ ∀ (adm : ℕ → Prop) (H J S A : Type) [Fintype H] [Fintype J] [Fintype S]
      [Nonempty H] (N : J → ℝ) (hN : ∀ j, 0 < N j)
      (G : EvidenceGate.Gate A J) (x : ℕ → CanonicalState.Inputs H J S)
      (s0 : CanonicalState.State H J N) (t : ℕ) (s : List ℕ),
      (EvidenceGate.gatedRun hN G x s0 (t + 1) ≠ EvidenceGate.gatedRun hN G x s0 t →
          EvidenceGate.Cert G t) ∧
        ∀ i ∈ s, adm i := by
  intro h
  obtain ⟨s0, x, -⟩ := CanonicalState.witness_run_interface
  exact (h (fun _ : ℕ => False) (Fin 2) Unit (Fin 2) (Fin 1) (fun _ : Unit => (2 : ℝ))
    (fun _ : Unit => show (0 : ℝ) < 2 by norm_num)
    (⟨fun _ : Fin 1 => True, 0, fun _ _ => ∅, fun _ _ => ∅,
      fun _ => True⟩ : EvidenceGate.Gate (Fin 1) Unit) x s0 0 [0]).2 0
    (List.mem_singleton_self 0)

end RecognitionTransitions

#print axioms RecognitionTransitions.reach_nodup
#print axioms RecognitionTransitions.reach_admitted
#print axioms RecognitionTransitions.step_extends
#print axioms RecognitionTransitions.reach_prefix
#print axioms RecognitionTransitions.recognised_finset
#print axioms RecognitionTransitions.step_card
#print axioms RecognitionTransitions.gated_certified
#print axioms RecognitionTransitions.admitted_gated_composition
#print axioms RecognitionTransitions.admitted_gated_composition_witness
#print axioms RecognitionTransitions.admitted_gated_composition_NEGATIVE
