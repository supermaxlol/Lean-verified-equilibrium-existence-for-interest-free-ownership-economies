/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EscPrimitives
import RightsObligations
import FinancingClaims

/-!
# Duplicate identification: ESC schema core

Status: PARTIAL (identification/separation bridge only; no
stage, no label upgrade, residual counts unchanged 0 / 2 / 10).

Registry Entry 6 (`ESC-1`..`ESC-6`). Inside the core schema
(Stages 1060-1069) three same-vocabulary objects were never
stated as one system: `EscPrimitives.Obligation` vs
`EscPrimitives.Settlement` (identical fields, `settle` between
them), `RightsObligations.book`/`total`/`duty`/`right`
(Stage 1064) vs `EscPrimitives.triggered` (Stage 1060), and
`FinancingClaims.Claim` (Stage 1067: obligation plus holder).
This file proves: obligation and settlement are the same data
(`settle` is an equivalence; `Settlement` is now an abbrev
alias of `Obligation` in `EscPrimitives`, not a second schema object); the book's total is the sum
of per-contract triggered totals, and duty-equals-right and
claims-total transport to the book by composing Stages
1064/1067; a claim is *not* its obligation (assignment changes
the holder, not the obligation — claim identity is strictly
finer, which is exactly the identity that must persist across
schema versions, Appendix A.1). The scalar
`ESCIntegratedSettlementEquilibrium.claimValueOf` (share × successor
stock, a real number) and the other `Claim` structures
(`DisputeAudit.Claim`, `DisputedFund.Claim`,
`StateContingentComputeClaims.Claim`) are different objects
sharing the name; inventoried for renaming in
`DUPLICATE_INVENTORY_AND_DEPRECATION.md`, not identified here.
`ESC-2`..`ESC-6` appearances remain untranslated coexistence;
nothing here versions the schema.

Downstream cone at `3eb47ed`: `EscPrimitives` 16 direct / 527
transitive importers, `RightsObligations` 9 / 518,
`FinancingClaims` 19 / 514. The alias was landed inside `EscPrimitives`
(deprecation item 5); renaming across the cone is not proposed.

Four tests: (1) witness at a stated obligation/contract/event;
(2) NEGATIVEs: no recognition ⇒ empty book and zero duty
(dropping recognition kills the obligation), assignment
changes claim identity while preserving the obligation
(dropping the holder distinction collapses two objects);
(3) composition reuses `RightsObligations.duty_eq_right`,
`FinancingClaims.claims_total`,
`RightsObligations.no_recognition_no_duty`; (4) hollow test:
the equivalence and book-total equations relate independently
defined objects, no supplied field is projected.

Not claimed: material existence of any underlying asset
(claim-asset collapse), truth of triggering events, schema
versioning or grandfathering, or identification with the
compute/post-wage/TEER/ZK ESC appearances.
-/

namespace ConnectDuplicates.Esc

variable {P K : Type*} [DecidableEq K]

/-- **Identification.** Obligation and settlement carry
identical data; `settle` is an equivalence. `Settlement` is
now an abbrev alias of `Obligation` (deprecation item 5). -/
def settleEquiv : EscPrimitives.Obligation P ≃
    EscPrimitives.Settlement P where
  toFun := EscPrimitives.settle
  invFun := fun s => ⟨s.payer, s.payee, s.amount, s.source⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem settleEquiv_apply (o : EscPrimitives.Obligation P) :
    settleEquiv o = EscPrimitives.settle o := rfl

/-- **Identification: book total.** The Stage 1064 book total
is the sum over contracts of Stage 1060 triggered totals. -/
theorem total_book (cs : List (EscPrimitives.Contract P K))
    (h : List (EscPrimitives.Event K)) (R : Finset ℕ) :
    RightsObligations.total (RightsObligations.book cs h R)
      = (cs.map fun c =>
          RightsObligations.total
            (EscPrimitives.triggered c h R)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [RightsObligations.book, List.flatMap_cons,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [RightsObligations.total, List.map_append, List.sum_append,
      ← ih]
    rfl

/-- Composition: duty equals right on the whole book
(Stage 1064's `duty_eq_right` at the book), and the claims
total of the book's obligations equals the book total
(Stage 1067's `claims_total`). -/
theorem book_accounting [DecidableEq P] [Fintype P]
    (cs : List (EscPrimitives.Contract P K))
    (h : List (EscPrimitives.Event K)) (R : Finset ℕ) :
    (∑ p, RightsObligations.duty
        (RightsObligations.book cs h R) p)
      = ∑ p, RightsObligations.right
          (RightsObligations.book cs h R) p ∧
    FinancingClaims.total
        ((RightsObligations.book cs h R).map
          FinancingClaims.ofOblig)
      = RightsObligations.total
          (RightsObligations.book cs h R) :=
  ⟨RightsObligations.duty_eq_right _,
   FinancingClaims.claims_total _⟩

/-- **NEGATIVE (no recognition, no obligation).** Dropping
recognition empties the book and zeroes every duty, however
many contracts and events are present. Composes Stage 1064's
`no_recognition_no_duty`. -/
theorem no_recognition_NEGATIVE [DecidableEq P]
    (cs : List (EscPrimitives.Contract P K))
    (h : List (EscPrimitives.Event K)) (p : P) :
    RightsObligations.book cs h ∅ = [] ∧
    RightsObligations.duty (RightsObligations.book cs h ∅) p
      = 0 := by
  rw [RightsObligations.no_recognition_no_duty]
  exact ⟨rfl, by simp [RightsObligations.duty,
    RightsObligations.total]⟩

/-- **NEGATIVE (claim ≠ obligation).** Assignment produces a
different claim with the same obligation and the same
settlement: claim identity is strictly finer than obligation
identity, so identifying `FinancingClaims.Claim` with
`Obligation` would erase the holder. -/
theorem claim_ne_obligation_NEGATIVE :
    ∃ (c : FinancingClaims.Claim (Fin 2)) (f : Fin 2),
      FinancingClaims.assign c f ≠ c ∧
      (FinancingClaims.assign c f).ob = c.ob ∧
      EscPrimitives.settle (FinancingClaims.assign c f).ob
        = EscPrimitives.settle c.ob := by
  refine ⟨⟨⟨0, 1, 5, 0⟩, 1⟩, 0, ?_, rfl, rfl⟩
  intro hcon
  have := congrArg FinancingClaims.Claim.holder hcon
  simp [FinancingClaims.assign] at this

/-- A recognised trigger event creates its obligation in the
book of a single contract; the same event unrecognised
creates nothing. -/
theorem recognised_creates_obligation
    (c : EscPrimitives.Contract P K)
    (e : EscPrimitives.Event K) (R : Finset ℕ)
    (hid : e.id ∈ R) (hkind : e.kind = c.trigger) :
    EscPrimitives.oblig c e ∈
      RightsObligations.book [c] [e] R := by
  simp [RightsObligations.book, EscPrimitives.triggered,
    EscPrimitives.Fires, hid, hkind]

/-- Witness: stated contract/event/obligation through the
whole chain — recognised, in the book, settled with amount
preserved. -/
theorem witness_concrete :
    EscPrimitives.oblig
        (⟨0, 1, (), 5⟩ : EscPrimitives.Contract (Fin 2) Unit)
        (⟨7, 0, ()⟩ : EscPrimitives.Event Unit)
      ∈ RightsObligations.book
          [⟨0, 1, (), 5⟩] [⟨7, 0, ()⟩] {7} ∧
    (settleEquiv (⟨0, 1, 5, 7⟩ :
        EscPrimitives.Obligation (Fin 2))).amount = 5 :=
  ⟨recognised_creates_obligation _ _ _ (by simp) rfl, rfl⟩

#print axioms ConnectDuplicates.Esc.settleEquiv
#print axioms ConnectDuplicates.Esc.settleEquiv_apply
#print axioms ConnectDuplicates.Esc.total_book
#print axioms ConnectDuplicates.Esc.book_accounting
#print axioms ConnectDuplicates.Esc.no_recognition_NEGATIVE
#print axioms ConnectDuplicates.Esc.claim_ne_obligation_NEGATIVE
#print axioms ConnectDuplicates.Esc.recognised_creates_obligation
#print axioms ConnectDuplicates.Esc.witness_concrete

end ConnectDuplicates.Esc
