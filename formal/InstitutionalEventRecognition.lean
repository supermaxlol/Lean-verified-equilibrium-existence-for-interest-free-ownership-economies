/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RecognisedReceipts

/-!
# InstitutionalEventRecognition (Stage 1549)

TEER roadmap 1517--1616, Stage 1549: `InstitutionalEventRecognition`. Integrated into the formal library in v2.33. Degenerate hypothesis: nothing is recognised at any date (recog = empty); general-recognition form is OPEN. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the supplied_bundle_projection content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `RecognisedReceipts.unrecognised_unpaid` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `supplied_bundle_projection` (bridge corollary; proof uses `RecognisedReceipts.unrecognised_unpaid`)
* `unreachable_paid_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace InstitutionalEventRecognition

noncomputable section

theorem supplied_bundle_projection {P : Type*} {adm upholds closed : ℕ → Prop}
    (b : RecognisedReceipts.DatedBook P)
    (hreach : ∀ t, DisputeFinality.Reach adm upholds closed (b.state t))
    (hrecog : ∀ t, (b.state t).recog = ∅) (t : ℕ) :
    RecognisedReceipts.receipts b t + RecognisedReceipts.receipts b t = 0 := by
  have h := RecognisedReceipts.unrecognised_unpaid b hreach hrecog t
  rw [h]
  norm_num


/-- NEGATIVE: same dated book shape as the witness, with the
reachability hypothesis dropped and nothing recognised at any date.
A paid set that no dispute path can reach still pays five, so
reachability is not decoration. -/
theorem unreachable_paid_NEGATIVE :
    ∃ b : RecognisedReceipts.DatedBook (Fin 2),
      (∀ t, (b.state t).recog = ∅) ∧
      ¬ DisputeFinality.Reach (fun _ => True) (fun _ => True)
          (fun _ => True) (b.state 1) ∧
      RecognisedReceipts.receipts b 0 = 5 := by
  set b : RecognisedReceipts.DatedBook (Fin 2) :=
    { buyer := 0, op := 1, price := 5, penalty := 2,
      hist := fun _ =>
        [⟨7, 0, ComputeEventStateContracts.JobKind.done⟩],
      state := fun t =>
        if t = 0 then DisputeFinality.init
        else ⟨∅, ∅, ∅, {7}⟩ } with hb
  have hdone1 : RecognisedReceipts.settledDone b 1 = 5 := by
    rw [hb]
    decide
  have hdone0 : RecognisedReceipts.settledDone b 0 = 0 := by
    rw [hb]
    decide
  have hout1 : RecognisedReceipts.settledOutage b 1 = 0 := by
    rw [hb]
    decide
  have hout0 : RecognisedReceipts.settledOutage b 0 = 0 := by
    rw [hb]
    decide
  refine ⟨b, ?_, ?_, ?_⟩
  · intro t
    rw [hb]
    by_cases ht : t = 0 <;> simp [ht, DisputeFinality.init]
  · intro hreach
    have hv := DisputeFinality.reach_inv hreach
    have hpaid : (7 : ℕ) ∈ (b.state 1).paid := by
      rw [hb]; simp
    have hfin := hv.2.1 hpaid
    rw [hb] at hfin
    simp at hfin
  · unfold RecognisedReceipts.receipts
    rw [hdone1, hdone0, hout1, hout0]
    norm_num


theorem witness_concrete :
    ∃ b : RecognisedReceipts.DatedBook (Fin 2),
      b.price = 5 ∧ b.buyer ≠ b.op ∧ (b.hist 0).length = 1 ∧
      RecognisedReceipts.receipts b 0 +
        RecognisedReceipts.receipts b 0 = 0 := by
  set b : RecognisedReceipts.DatedBook (Fin 2) :=
    { buyer := 0, op := 1, price := 5, penalty := 2,
      hist := fun _ =>
        [⟨7, 0, ComputeEventStateContracts.JobKind.done⟩],
      state := fun _ => DisputeFinality.init } with hb
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · rw [hb]
  · rw [hb]; decide
  · rw [hb]; rfl
  · exact supplied_bundle_projection (adm := fun _ => False) (upholds := fun _ => False)
      (closed := fun _ => False) b
      (fun _ => by rw [hb]; exact DisputeFinality.Reach.init)
      (fun _ => by rw [hb]; simp [DisputeFinality.init]) 0

#print axioms InstitutionalEventRecognition.supplied_bundle_projection
#print axioms InstitutionalEventRecognition.unreachable_paid_NEGATIVE
#print axioms InstitutionalEventRecognition.witness_concrete

end

end InstitutionalEventRecognition
