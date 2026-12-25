/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EventEconomy

/-!

**Status: PROVED.**
# From events and evidence to recognised states (Stage 1101)

**Results.**
* `state_valid`: every reachable dispute state under the evidence rule of Stage 1069 has paid
  inside final, final inside recognised, no reversed event recognised, and every recognised
  identifier names a recorded event that an on-time authorised quorum admitted.
* `recognised_happened`: if honest reporters report the truth and fewer than `k` authorised
  reporters are dishonest, every recognised event happened. So every paid event happened.
* `recognised_not_happened_NEGATIVE` (NEGATIVE): without the honesty bound, a reachable state
  can recognise an event that did not happen. Honest reporters still report the truth.

**Built on.** Stage 1062 (`honest_quorum_true`), Stage 1068 (`reach_inv`), Stage 1069
(`admRule`, `recognition_not_truth`).

**Not claimed here.** That reporters are honest. Honesty is an assumption about the evidence
system, and Stages 1051-1058 give the incentive conditions under which it holds.
-/

namespace EventsToStates

open EscPrimitives EvidenceAdmission DisputeFinality

variable {A K : Type*}

theorem state_valid {h : List (Event K)} {auth : Finset A} {k w : ℕ} {r : ℕ → A → Bool}
    {tf : ℕ → ℕ} {upholds closed : ℕ → Prop} {s : St}
    (hs : Reach (EscTransition.admRule h auth k w r tf) upholds closed s) :
    s.paid ⊆ s.fin ∧ s.fin ⊆ s.recog ∧ Disjoint s.rev s.recog ∧
      ∀ i ∈ s.recog, ∃ e ∈ h, e.id = i ∧ Admits auth k w (r i) (tf i) e := by
  obtain ⟨hfr, hpf, hd, ha⟩ := reach_inv hs
  exact ⟨hpf, hfr, hd, ha⟩

theorem recognised_happened {h : List (Event K)} {auth : Finset A} {k w : ℕ}
    {r : ℕ → A → Bool} {tf : ℕ → ℕ} {upholds closed : ℕ → Prop} {s : St}
    (hs : Reach (EscTransition.admRule h auth k w r tf) upholds closed s)
    (happened : ℕ → Prop) [DecidablePred happened] (honest : A → Prop) [DecidablePred honest]
    (htruth : ∀ i, ∀ a ∈ auth, honest a → r i a = decide (happened i))
    (hfew : (auth.filter fun a => ¬ honest a).card < k) :
    (∀ i ∈ s.recog, happened i) ∧ ∀ i ∈ s.paid, happened i := by
  have hr : ∀ i ∈ s.recog, happened i := by
    intro i hi
    obtain ⟨-, -, -, hadm⟩ := state_valid hs
    obtain ⟨e, -, -, he⟩ := hadm i hi
    exact honest_quorum_true honest (htruth i) hfew he
  obtain ⟨hpf, hfr, -, -⟩ := state_valid hs
  exact ⟨hr, fun i hi => hr i (hfr (hpf hi))⟩

/-- NEGATIVE. Drop the honesty bound in `recognised_happened`.
One authorised reporter reports yes. That reporter is dishonest.
The event did not happen. The reachable state still recognises it. -/
theorem recognised_not_happened_NEGATIVE :
    (Reach (EscTransition.admRule ([⟨0, 0, ()⟩] : List (Event Unit)) ({()} : Finset Unit)
        1 0 (fun _ _ => true) (fun _ => 0))
      (fun _ => True) (fun _ => True) (⟨{0}, ∅, ∅, ∅⟩ : St)) ∧
      (∀ i : ℕ, ∀ a : Unit, a ∈ ({()} : Finset Unit) → (fun _ => False) a →
        (fun _ _ => true) i a = decide ((fun _ => False) i)) ∧
      ¬ (({()} : Finset Unit).filter fun a => ¬ (fun _ => False) a).card < 1 ∧
      ¬ ∀ i ∈ (⟨{0}, ∅, ∅, ∅⟩ : St).recog, (fun _ => False) i := by
  refine ⟨?_, fun i a _ ha => False.elim ha, by decide, by simp⟩
  refine Reach.step Reach.init ?_
  refine Step.recognise DisputeFinality.init 0 ?_ (by simp [DisputeFinality.init])
    (by simp [DisputeFinality.init])
  refine ⟨⟨0, 0, ()⟩, by simp, rfl, ?_⟩
  refine ⟨by decide, le_rfl, le_rfl⟩

/-- Witness (Stage 1101): `recognised_happened` applied by name. One
authorised reporter reports yes on time about event `0`, which happened;
the reporter is honest, so the honesty bound `hfew` holds (`0 < 1`), and
the reachable state recognises event `0`. -/
theorem witness_recognised_happened :
    (0 : ℕ) ∈ ({0} : Finset ℕ) ∧
    ((∀ i ∈ ({0} : Finset ℕ), (fun _ => True) i) ∧
      ∀ i ∈ (∅ : Finset ℕ), (fun _ => True) i) := by
  have hs : Reach (EscTransition.admRule ([⟨0, 0, ()⟩] : List (Event Unit))
        ({()} : Finset Unit) 1 0 (fun _ _ => true) (fun _ => 0))
      (fun _ => True) (fun _ => True) (⟨{0}, ∅, ∅, ∅⟩ : St) := by
    refine Reach.step Reach.init ?_
    refine Step.recognise DisputeFinality.init 0 ?_ (by simp [DisputeFinality.init])
      (by simp [DisputeFinality.init])
    refine ⟨⟨0, 0, ()⟩, by simp, rfl, ?_⟩
    refine ⟨by decide, le_rfl, le_rfl⟩
  refine ⟨by simp, recognised_happened hs (fun _ => True) (fun _ => True)
    (fun i a _ _ => by simp) (by decide)⟩

/-- NEGATIVE (Stage 1101): dropping the single named hypothesis `htruth`
(honest reporters tell the truth) in the same model breaks the conclusion
of `recognised_happened`: the same reachable state recognises event `0`,
the honesty bound `hfew` still holds, but the honest reporter reports yes
about an event that did not happen. -/
theorem recognised_happened_NEGATIVE :
    (Reach (EscTransition.admRule ([⟨0, 0, ()⟩] : List (Event Unit))
        ({()} : Finset Unit) 1 0 (fun _ _ => true) (fun _ => 0))
      (fun _ => True) (fun _ => True) (⟨{0}, ∅, ∅, ∅⟩ : St)) ∧
    (({()} : Finset Unit).filter fun a => ¬ (fun _ => True) a).card < 1 ∧
    ¬ (∀ i : ℕ, ∀ a : Unit, a ∈ ({()} : Finset Unit) → (fun _ => True) a →
        (fun _ _ => true) i a = decide ((fun _ => False) i)) ∧
    ¬ ∀ i ∈ ({0} : Finset ℕ), (fun _ => False) i := by
  refine ⟨?_, by decide, fun htruth => ?_, by simp⟩
  · refine Reach.step Reach.init ?_
    refine Step.recognise DisputeFinality.init 0 ?_ (by simp [DisputeFinality.init])
      (by simp [DisputeFinality.init])
    refine ⟨⟨0, 0, ()⟩, by simp, rfl, ?_⟩
    refine ⟨by decide, le_rfl, le_rfl⟩
  · have h := htruth 0 () (by simp) True.intro
    simp at h

end EventsToStates

#print axioms EventsToStates.state_valid
#print axioms EventsToStates.recognised_happened
#print axioms EventsToStates.recognised_not_happened_NEGATIVE
#print axioms EventsToStates.witness_recognised_happened
#print axioms EventsToStates.recognised_happened_NEGATIVE
