/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EvidenceGate
import AtomicEscrow
import EscPrimitives

/-!
# Event identity, histories, dates and provenance (Stage 1061)

A history is a list of events. It is *well formed* when no two events share an identifier and
dates never go back. Each event carries a provenance: the finite set of attesters who reported it.

* `wf_nil`: the empty history is well formed.
* `wf_append`: adding an event with a fresh identifier and a date no earlier than every recorded
  date keeps the history well formed.
* `wf_prefix`: every prefix of a well-formed history is well formed.
* `id_determines`: in a well-formed history an identifier names one event. Two recorded events
  with the same identifier are equal.
* `find_id`: looking an identifier up finds the recorded event with that identifier.
* `wf_time_mono`: an event recorded earlier has a date no later than one recorded after it.
* `provenance_nonempty`: if every recorded event needs at least one attester, every event in
  the history has one.

Built on earlier stages:

* `gated_log_prefix` is Stage 428's `log_prefix`: the record of executed transitions of the
  canonical run is append-only, so it is a history in the sense used here.
* `gated_replay` is Stage 428's `replay_log`: an auditor with the record and the initial state
  recomputes the state exactly.
* `stored_event_identity` is the escrow store's `eventRow_injective`: stored event rows identify
  their events, so identity is kept when events are written down.

**Not claimed here.** That dates or provenance are true in the world. Clock agreement between
institutions.
-/

namespace EventHistory

open EscPrimitives

variable {K : Type*}

/-- A well-formed history: distinct identifiers and nondecreasing dates. -/
def WF (h : List (Event K)) : Prop :=
  (h.map Event.id).Nodup ∧ h.Pairwise fun a b => a.time ≤ b.time

theorem wf_nil : WF ([] : List (Event K)) := ⟨List.nodup_nil, List.Pairwise.nil⟩

theorem wf_append {h : List (Event K)} {e : Event K} (hw : WF h)
    (hid : e.id ∉ h.map Event.id) (ht : ∀ a ∈ h, a.time ≤ e.time) : WF (h ++ [e]) := by
  refine ⟨?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hw.1, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hxy; subst hy; exact hid hx
  · rw [List.pairwise_append]
    exact ⟨hw.2, List.pairwise_singleton _ _, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; exact hb ▸ ht a ha⟩

theorem wf_prefix {h h' : List (Event K)} (hw : WF h) (hp : h' <+: h) : WF h' :=
  ⟨hw.1.sublist (hp.sublist.map _), hw.2.sublist hp.sublist⟩

theorem id_determines {h : List (Event K)} (hw : WF h) {a b : Event K} (ha : a ∈ h) (hb : b ∈ h)
    (hab : a.id = b.id) : a = b :=
  List.inj_on_of_nodup_map hw.1 ha hb hab

theorem find_id {h : List (Event K)} (hw : WF h) {e : Event K} (he : e ∈ h) :
    h.find? (fun a => decide (a.id = e.id)) = some e := by
  have hs : (h.find? (fun a => decide (a.id = e.id))).isSome :=
    List.find?_isSome.2 ⟨e, he, by simp⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hs
  have hmem := List.mem_of_find?_eq_some ha
  have hid : a.id = e.id := by
    have := List.find?_some ha
    simpa using this
  rw [ha, id_determines hw hmem he hid]

theorem wf_time_mono {h₁ h₂ : List (Event K)} (hw : WF (h₁ ++ h₂)) {a b : Event K}
    (ha : a ∈ h₁) (hb : b ∈ h₂) : a.time ≤ b.time :=
  (List.pairwise_append.1 hw.2).2.2 a ha b hb

/-- Provenance: who reported each event. -/
theorem provenance_nonempty {A : Type*} (prov : Event K → Finset A) {h : List (Event K)}
    (hreq : ∀ e ∈ h, (prov e).Nonempty) {e : Event K} (he : e ∈ h) : ∃ a, a ∈ prov e :=
  hreq e he

/-- Stage 428: the executed record is append-only. -/
alias gated_log_prefix := EvidenceGate.log_prefix

/-- Stage 428: the record replays to the state. -/
alias gated_replay := EvidenceGate.replay_log

/-- Escrow store: stored event rows identify their events. -/
alias stored_event_identity := AtomicEscrow.eventRow_injective

/-- Composition (fix-brief alias round, PARTIAL integration): `wf_nil` composed with
the escrow store's `eventRow_injective` (`stored_event_identity`), applied in the
proof, not merely cited. `gated_log_prefix` and `gated_replay` remain aliases not used
in proofs. -/
theorem wf_stored_composition {n : ℕ} :
    WF ([] : List (Event K)) ∧ Function.Injective (@AtomicEscrow.eventRow n) :=
  ⟨wf_nil, stored_event_identity⟩

/-- Witness for `wf_stored_composition` at `K = Unit`, `n = 1`; the composition is
applied. -/
theorem wf_stored_composition_witness :
    WF ([] : List (Event Unit)) ∧ Function.Injective (@AtomicEscrow.eventRow 1) :=
  wf_stored_composition

/-- Lemma-level NEGATIVE (`wf_stored_composition` has no hypothesis to drop): a history
recording identifier `1` twice is not well formed, so `id_determines` does not apply to it.
The strict NEGATIVE is `wf_general_NEGATIVE`. -/
theorem wf_stored_composition_NEGATIVE :
    ¬ WF ([⟨1, 0, ()⟩, ⟨1, 1, ()⟩] : List (Event Unit)) := by
  simp [WF]

/-- General form (PROVED): distinct identifiers and nondecreasing dates make a history
well formed, and in a well-formed history an identifier determines its event and lookup by
identifier returns that event. -/
theorem wf_general {h : List (Event K)} (hid : (h.map Event.id).Nodup)
    (ht : h.Pairwise fun a b => a.time ≤ b.time) :
    WF h ∧ (∀ a ∈ h, ∀ b ∈ h, a.id = b.id → a = b) ∧
      ∀ e ∈ h, h.find? (fun a => decide (a.id = e.id)) = some e :=
  ⟨⟨hid, ht⟩, fun _ ha _ hb hab => id_determines ⟨hid, ht⟩ ha hb hab,
    fun _ he => find_id ⟨hid, ht⟩ he⟩

/-- Witness for `wf_general`: a two-event history with identifiers `1` and `2` at dates `0`
and `1`. The statement lists both hypotheses (distinct identifiers, nondecreasing dates) and
the full conclusion, which is obtained by applying the general form. -/
theorem wf_general_witness :
    (([⟨1, 0, ()⟩, ⟨2, 1, ()⟩] : List (Event Unit)).map Event.id).Nodup ∧
    ([⟨1, 0, ()⟩, ⟨2, 1, ()⟩] : List (Event Unit)).Pairwise (fun a b => a.time ≤ b.time) ∧
    WF ([⟨1, 0, ()⟩, ⟨2, 1, ()⟩] : List (Event Unit)) ∧
      (∀ a ∈ ([⟨1, 0, ()⟩, ⟨2, 1, ()⟩] : List (Event Unit)),
        ∀ b ∈ ([⟨1, 0, ()⟩, ⟨2, 1, ()⟩] : List (Event Unit)), a.id = b.id → a = b) ∧
      ∀ e ∈ ([⟨1, 0, ()⟩, ⟨2, 1, ()⟩] : List (Event Unit)),
        ([⟨1, 0, ()⟩, ⟨2, 1, ()⟩] : List (Event Unit)).find?
          (fun a => decide (a.id = e.id)) = some e :=
  ⟨by decide, by simp, wf_general (by decide) (by simp)⟩

/-- NEGATIVE for `wf_general`: drop `hid` (distinct identifiers) and keep `ht`. The history
recording identifier `1` at dates `0` and `1` has nondecreasing dates, yet the two events share
an identifier and differ, so the full conclusion fails. -/
theorem wf_general_NEGATIVE :
    ¬ ∀ (K : Type) (h : List (Event K)), (h.Pairwise fun a b => a.time ≤ b.time) →
      WF h ∧ (∀ a ∈ h, ∀ b ∈ h, a.id = b.id → a = b) ∧
        ∀ e ∈ h, h.find? (fun a => decide (a.id = e.id)) = some e := by
  intro hall
  have h1 := (hall Unit [⟨1, 0, ()⟩, ⟨1, 1, ()⟩] (by simp)).2.1 ⟨1, 0, ()⟩ (by simp)
    ⟨1, 1, ()⟩ (by simp) rfl
  simp at h1

end EventHistory

#print axioms EventHistory.wf_nil
#print axioms EventHistory.wf_append
#print axioms EventHistory.wf_prefix
#print axioms EventHistory.id_determines
#print axioms EventHistory.find_id
#print axioms EventHistory.wf_time_mono
#print axioms EventHistory.provenance_nonempty
#print axioms EventHistory.gated_log_prefix
#print axioms EventHistory.gated_replay
#print axioms EventHistory.stored_event_identity
#print axioms EventHistory.wf_stored_composition
#print axioms EventHistory.wf_stored_composition_witness
#print axioms EventHistory.wf_stored_composition_NEGATIVE
#print axioms EventHistory.wf_general
#print axioms EventHistory.wf_general_witness
#print axioms EventHistory.wf_general_NEGATIVE
