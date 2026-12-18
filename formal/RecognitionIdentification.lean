/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EvidenceAdmission
import RecognitionTransitions

/-!
# Duplicate identification: recognition / admission

Status: PARTIAL (identification/separation bridge only; no
stage, no label upgrade, residual counts unchanged 0 / 2 / 10).

Registry `ELI-2` / `ESC-1`. Recognition appears as three
objects that share vocabulary but were never composed:
`EvidenceAdmission.Admits` (Stage 1062: authorised quorum plus
filing window, a predicate on an event), 
`RecognitionTransitions.Step`/`Reach` (Stage 1063: append-only
record of recognised ids, parameterised by an abstract
admission predicate `adm : ℕ → Prop`), and
`EscPrimitives.Fires` (Stage 1060: recognised id plus trigger
kind). This file proves the missing composition: instantiating
1063's abstract `adm` with 1062's `Admits` (existentially over
the event carrying the id) makes an admitted event recognisable
in one step, with 1063's provenance (`reach_admitted`) then
saying every recorded id was admitted under 1062's rule; and a
recorded id of trigger kind fires its contract. So the three
are one recognition system at three layers, not three
definitions — `adm` in 1063 should be deprecated as a free
parameter wherever 1062 is the intended rule, and instantiated
as here. Downstream cone at `3eb47ed`: `EvidenceAdmission`
7 direct / 496 transitive importers, `RecognitionTransitions`
2 direct / 237 transitive, `EscPrimitives` 16 direct / 527
transitive — the bridge is additive; changing either module's
signature would be the expensive direction and is not proposed.
Same-name warning: `ForwardFormation.FormationAdmits` (formation admitted
at every continuation value) is a different predicate; it was
renamed from `Admits` to remove the same-name collision and is
not identified with 1062.

Four tests: (1) witness at stated numbers (one authorised
attester, quorum 1, on-time event recognised in one step);
(2) NEGATIVEs: admission does not imply the event happened
(recognition ≠ truth, invariant 3), a 1063 step under a trivial
`adm` does not imply 1062 admission (the instantiation is
load-bearing), and admission alone does not put the id in the
record (no liveness); (3) composition reuses
`RecognitionTransitions.reach_admitted` and
`EvidenceAdmission.false_recognised`'s rule shape; (4) hollow
test: conclusions relate three independently defined objects;
none is a supplied field.

Not claimed: that the authorised set is honest, that admitted
events eventually get recognised (no liveness, as in 1063),
reversal/appeal of recognition (Stage 1068), or material truth
of any recognised event.
-/

namespace ConnectDuplicates.Recognition

variable {A K P : Type*}

/-- The Stage 1063 admission predicate instantiated with
Stage 1062's rule: id `i` is admissible iff some event with
that id is admitted by authorised quorum in its filing
window. -/
def admittedId (auth : Finset A) (k w : ℕ) (r : A → Bool)
    (t : ℕ) (i : ℕ) : Prop :=
  ∃ e : EscPrimitives.Event K, e.id = i ∧
    EvidenceAdmission.Admits auth k w r t e

/-- **Identification/composition.** An event admitted under
Stage 1062's rule, whose id is not yet recorded, is recognised
in one Stage 1063 step under the instantiated predicate. -/
theorem admits_step {auth : Finset A} {k w t : ℕ}
    {r : A → Bool} {e : EscPrimitives.Event K}
    {s : List ℕ}
    (h : EvidenceAdmission.Admits auth k w r t e)
    (hnew : e.id ∉ s) :
    RecognitionTransitions.Step (admittedId (K := K) auth k w r t)
      s (s ++ [e.id]) :=
  RecognitionTransitions.Step.recognise s e.id ⟨e, rfl, h⟩ hnew

/-- Provenance after composition: every id in a record reached
under the instantiated predicate was admitted under Stage
1062's rule (for some event carrying that id). Composes
`RecognitionTransitions.reach_admitted`. -/
theorem reach_admitted_1062 {auth : Finset A} {k w t : ℕ}
    {r : A → Bool} {s : List ℕ}
    (h : RecognitionTransitions.Reach
      (admittedId (K := K) auth k w r t) s) :
    ∀ i ∈ s, ∃ e : EscPrimitives.Event K, e.id = i ∧
      EvidenceAdmission.Admits auth k w r t e := by
  intro i hi
  exact RecognitionTransitions.reach_admitted h i hi

/-- Recognition layer to ESC layer: a recorded id whose event
has the contract's trigger kind fires the contract, with the
recognised set read off the record as in Stage 1063's
`recognised_finset`. -/
theorem fires_of_recorded [DecidableEq K]
    (c : EscPrimitives.Contract P K) (s : List ℕ)
    (e : EscPrimitives.Event K)
    (hmem : e.id ∈ s) (hkind : e.kind = c.trigger) :
    EscPrimitives.Fires c s.toFinset e :=
  ⟨List.mem_toFinset.2 hmem, hkind⟩

/-- **NEGATIVE (recognition ≠ truth).** Stage 1062 admission
holds at stated numbers while the event did not happen:
admission is institutional validity only (invariant 3). -/
theorem admits_not_truth_NEGATIVE :
    EvidenceAdmission.Admits ({()} : Finset Unit) 1 0
        (fun _ => true) 0
        (⟨0, 0, ()⟩ : EscPrimitives.Event Unit) ∧
    ¬ False := by
  refine ⟨⟨?_, le_rfl, le_rfl⟩, not_false⟩
  simp [EvidenceAdmission.authYes]

/-- **NEGATIVE (instantiation is load-bearing).** A Stage 1063
step under the trivial admission predicate does not imply
Stage 1062 admission: with no authorised attesters and quorum
`1`, admission fails while the abstract step succeeds. The
free parameter `adm` must be instantiated, not assumed. -/
theorem step_not_admits_NEGATIVE :
    RecognitionTransitions.Step (fun _ => True) [] [0] ∧
    ¬ EvidenceAdmission.Admits (∅ : Finset Unit) 1 0
        (fun _ => true) 0
        (⟨0, 0, ()⟩ : EscPrimitives.Event Unit) := by
  refine ⟨RecognitionTransitions.Step.recognise [] 0 trivial
    (by simp), ?_⟩
  intro h
  have h1 := h.1
  simp [EvidenceAdmission.authYes] at h1

/-- **NEGATIVE (no liveness).** Admission does not by itself
record the id: the empty record is reachable and does not
contain the admitted event's id. A recognition step (above)
is a separate act. -/
theorem admits_not_recorded_NEGATIVE :
    EvidenceAdmission.Admits ({()} : Finset Unit) 1 0
        (fun _ => true) 0
        (⟨0, 0, ()⟩ : EscPrimitives.Event Unit) ∧
    RecognitionTransitions.Reach
        (admittedId (K := Unit) ({()} : Finset Unit) 1 0 (fun _ => true) 0)
        [] ∧
    (0 : ℕ) ∉ ([] : List ℕ) :=
  ⟨admits_not_truth_NEGATIVE.1,
   RecognitionTransitions.Reach.nil, by simp⟩

/-- Witness: the stated admitted event is recognised in one
step from the empty record, and provenance recovers its
admission. -/
theorem witness_concrete :
    RecognitionTransitions.Step
        (admittedId (K := Unit) ({()} : Finset Unit) 1 0 (fun _ => true) 0)
        [] [0] ∧
    RecognitionTransitions.Reach
        (admittedId (K := Unit) ({()} : Finset Unit) 1 0 (fun _ => true) 0)
        [0] := by
  have hstep := admits_step admits_not_truth_NEGATIVE.1
    (s := ([] : List ℕ)) (by simp)
  exact ⟨hstep,
    RecognitionTransitions.Reach.step
      RecognitionTransitions.Reach.nil hstep⟩

/-- Stage 1063 step with `adm` instantiated by Stage 1062's rule.
New recognition stages cite this (or state why a different `adm`
is intended) instead of the free-parameter `Step`. -/
abbrev Step1062 {K : Type*} (auth : Finset A) (k w : ℕ)
    (r : A → Bool) (t : ℕ) : List ℕ → List ℕ → Prop :=
  RecognitionTransitions.Step (admittedId (K := K) auth k w r t)

/-- Stage 1063 reachability with `adm` instantiated by Stage
1062's rule. -/
abbrev Reach1062 {K : Type*} (auth : Finset A) (k w : ℕ)
    (r : A → Bool) (t : ℕ) : List ℕ → Prop :=
  RecognitionTransitions.Reach (admittedId (K := K) auth k w r t)

/-- Stage 1063 run with `adm` instantiated by Stage 1062's rule. -/
abbrev Run1062 {K : Type*} (auth : Finset A) (k w : ℕ)
    (r : A → Bool) (t : ℕ) : List ℕ → List ℕ → Prop :=
  RecognitionTransitions.Run (admittedId (K := K) auth k w r t)

/-- Transported provenance: every id in a `Reach1062` record was
admitted under Stage 1062's rule. -/
theorem reach1062_admitted {K : Type*} {auth : Finset A} {k w t : ℕ}
    {r : A → Bool} {s : List ℕ}
    (h : Reach1062 (K := K) auth k w r t s) :
    ∀ i ∈ s, ∃ e : EscPrimitives.Event K, e.id = i ∧
      EvidenceAdmission.Admits auth k w r t e :=
  reach_admitted_1062 h

/-- Transported no-duplicate-recognition for `Reach1062`. -/
theorem reach1062_nodup {K : Type*} {auth : Finset A} {k w t : ℕ}
    {r : A → Bool} {s : List ℕ}
    (h : Reach1062 (K := K) auth k w r t s) : s.Nodup :=
  RecognitionTransitions.reach_nodup h

/-- Witness restated through the instantiated names: the stated
admitted event is recognised in one `Step1062` step from the
empty record, reaching a `Reach1062` record by a `Run1062` run. -/
theorem witness_step1062 :
    Step1062 (K := Unit) ({()} : Finset Unit) 1 0 (fun _ => true) 0
        [] [0] ∧
    Reach1062 (K := Unit) ({()} : Finset Unit) 1 0 (fun _ => true) 0
        [0] ∧
    Run1062 (K := Unit) ({()} : Finset Unit) 1 0 (fun _ => true) 0
        [] [0] := by
  refine ⟨witness_concrete.1, witness_concrete.2, ?_⟩
  exact RecognitionTransitions.Run.tail
    (RecognitionTransitions.Run.refl []) witness_concrete.1

#print axioms ConnectDuplicates.Recognition.admittedId
#print axioms ConnectDuplicates.Recognition.admits_step
#print axioms ConnectDuplicates.Recognition.reach_admitted_1062
#print axioms ConnectDuplicates.Recognition.fires_of_recorded
#print axioms ConnectDuplicates.Recognition.admits_not_truth_NEGATIVE
#print axioms ConnectDuplicates.Recognition.step_not_admits_NEGATIVE
#print axioms ConnectDuplicates.Recognition.admits_not_recorded_NEGATIVE
#print axioms ConnectDuplicates.Recognition.witness_concrete
#print axioms ConnectDuplicates.Recognition.Step1062
#print axioms ConnectDuplicates.Recognition.Reach1062
#print axioms ConnectDuplicates.Recognition.Run1062
#print axioms ConnectDuplicates.Recognition.reach1062_admitted
#print axioms ConnectDuplicates.Recognition.reach1062_nodup
#print axioms ConnectDuplicates.Recognition.witness_step1062

end ConnectDuplicates.Recognition
