/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EconomicEventRecognition

/-!
# ProductiveEventGeneration (Stage 1547)

TEER roadmap 1517--1616, Stage 1547: `ProductiveEventGeneration`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the supplied_bundle_projection content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `EconomicEventRecognition.package_nothing_unrecognised` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `supplied_bundle_projection` (bridge corollary; proof uses `EconomicEventRecognition.package_nothing_unrecognised`)
* `recognised_trigger_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace ProductiveEventGeneration

noncomputable section

theorem supplied_bundle_projection {P J : Type*}
    (pkg : EconomicEventRecognition.RecognitionPackage P J)
    (h : List (EscPrimitives.Event ComputeEventStateContracts.JobKind)) :
    (EscPrimitives.triggered
        (ComputeEventStateContracts.useContract pkg.book.buyer pkg.book.op pkg.book.price)
        h ∅).length +
      (EscPrimitives.triggered
        (ComputeEventStateContracts.serviceContract pkg.book.op pkg.book.buyer pkg.book.penalty)
        h ∅).length = 0 := by
  have hb := EconomicEventRecognition.package_nothing_unrecognised pkg h
  rw [hb.1, hb.2]
  simp


/-- NEGATIVE: the empty recognised set in the supplied_bundle_projection is doing the
work. Recognising the finished job triggers exactly one obligation
of five from buyer zero to operator one. -/
theorem recognised_trigger_NEGATIVE :
    EscPrimitives.triggered
        (ComputeEventStateContracts.useContract (0 : Fin 2) 1 5)
        [⟨7, 0, ComputeEventStateContracts.JobKind.done⟩] {7} =
      [⟨0, 1, 5, 7⟩] ∧
    EscPrimitives.triggered
        (ComputeEventStateContracts.useContract (0 : Fin 2) 1 5)
        [⟨7, 0, ComputeEventStateContracts.JobKind.done⟩] ∅ = [] := by
  constructor <;> decide


theorem witness_concrete :
    ∃ pkg : EconomicEventRecognition.RecognitionPackage (Fin 2)
        (Fin 1),
      ∃ h : List (EscPrimitives.Event
          ComputeEventStateContracts.JobKind),
        pkg.book.price = 5 ∧ pkg.book.buyer ≠ pkg.book.op ∧
        h.length = 2 ∧
        (EscPrimitives.triggered
            (ComputeEventStateContracts.useContract pkg.book.buyer
              pkg.book.op pkg.book.price) h ∅).length +
          (EscPrimitives.triggered
            (ComputeEventStateContracts.serviceContract pkg.book.op
              pkg.book.buyer pkg.book.penalty) h ∅).length = 0 := by
  set pkg : EconomicEventRecognition.RecognitionPackage (Fin 2)
      (Fin 1) :=
    { book :=
        { buyer := 0, op := 1, price := 5, penalty := 2,
          hist := fun _ =>
            [⟨7, 0, ComputeEventStateContracts.JobKind.done⟩,
              ⟨8, 0, ComputeEventStateContracts.JobKind.outage⟩],
          state := fun _ => DisputeFinality.init },
      gates := { quality := 1, audit := 1, attest := 1 },
      quantities :=
        { p := 1, C := 1, labour := 1, wage := 1, inputBill := 1,
          maintenance := 1, capex := 1, financeIn := 1,
          distributions := 1, resale := 1, reserveIn := 1,
          reserveDraw := 1, escrowIn := 1, escrowOut := 1,
          falseSettled := 1, nextServiceable := fun _ => 1,
          newEvents := [], nextDispute := DisputeFinality.init },
      stocks :=
        { cash := 1, reserve := 1, receivables := 1, escrow := 1,
          serviceable := fun _ => 1, hist := [],
          dispute := DisputeFinality.init } } with hpkg
  refine ⟨pkg,
    [⟨7, 0, ComputeEventStateContracts.JobKind.done⟩,
      ⟨8, 0, ComputeEventStateContracts.JobKind.outage⟩],
    ?_, ?_, rfl, supplied_bundle_projection pkg _⟩
  · rw [hpkg]
  · rw [hpkg]; decide

#print axioms ProductiveEventGeneration.supplied_bundle_projection
#print axioms ProductiveEventGeneration.recognised_trigger_NEGATIVE
#print axioms ProductiveEventGeneration.witness_concrete

end

end ProductiveEventGeneration
