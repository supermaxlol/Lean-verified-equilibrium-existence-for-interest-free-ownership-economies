import CommonEconomicOntology
import Mathlib

/-!
# Ownership issuance, transfer and redemption accounting

Ownership positions evolve through four separately represented flows:
new issuance, incoming transfers, outgoing transfers and redemption.
Internal transfers cancel in the aggregate register. Issuance and redemption
remain genuine changes in aggregate registered rights.

This is an accounting identity. It does not assume that issuance is backed
by productive investment; that backing relation is a separate economic
constraint to be connected to asset and claim coordinates.
-/

noncomputable section
open scoped BigOperators

namespace CommonOwnershipFlowAccounting

variable {Holder Object Right Date : Type*} [Fintype Holder]

/-- One-period flows for a single ownership object, right and date.
Transfers are recorded separately on the two sides of the holder ledger. -/
structure OwnershipFlows (Holder : Type*) where
  issuance : Holder → ℝ
  transferIn : Holder → ℝ
  transferOut : Holder → ℝ
  redemption : Holder → ℝ

/-- Holder positions after issuance, transfers and redemption. -/
def nextPosition
    (position : Holder → ℝ)
    (f : OwnershipFlows Holder) : Holder → ℝ :=
  fun h => position h + f.issuance h + f.transferIn h
    - f.transferOut h - f.redemption h

/-- Aggregate internal transfers balance across the holder population. -/
def TransfersBalance (f : OwnershipFlows Holder) : Prop :=
  (∑ h, f.transferIn h) = ∑ h, f.transferOut h

/-- Aggregate ownership after the transition equals the previous register,
plus issuance, less redemption, whenever internal transfers balance. -/
theorem aggregate_nextPosition
    (position : Holder → ℝ)
    (f : OwnershipFlows Holder)
    (hTransfers : TransfersBalance f) :
    (∑ h, nextPosition position f h) =
      (∑ h, position h) + (∑ h, f.issuance h)
        - (∑ h, f.redemption h) := by
  classical
  unfold nextPosition TransfersBalance at *
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hTransfers]
  ring

/-- If issuance and redemption both vanish, balanced internal transfers
preserve the aggregate ownership register. -/
theorem aggregate_preserved_by_internal_transfers
    (position : Holder → ℝ)
    (f : OwnershipFlows Holder)
    (hTransfers : TransfersBalance f)
    (hIssue : ∀ h, f.issuance h = 0)
    (hRedeem : ∀ h, f.redemption h = 0) :
    (∑ h, nextPosition position f h) = ∑ h, position h := by
  rw [aggregate_nextPosition position f hTransfers]
  simp [hIssue, hRedeem]

/-- With no transfers or redemption, aggregate registered rights increase
by exactly total issuance. -/
theorem aggregate_increases_by_issuance
    (position : Holder → ℝ)
    (f : OwnershipFlows Holder)
    (hIn : ∀ h, f.transferIn h = 0)
    (hOut : ∀ h, f.transferOut h = 0)
    (hRedeem : ∀ h, f.redemption h = 0) :
    (∑ h, nextPosition position f h) =
      (∑ h, position h) + (∑ h, f.issuance h) := by
  classical
  unfold nextPosition
  simp [hIn, hOut, hRedeem, Finset.sum_add_distrib]

/-- The common ontology register can be updated at one object/right/date
using the holder-level flow equation, leaving all other coordinates intact. -/
def updateRegister
    (r : CommonEconomicOntology.OwnershipRegister Holder Object Right Date)
    (f : OwnershipFlows Holder)
    (o : Object) (k : Right) (t : Date) :
    CommonEconomicOntology.OwnershipRegister Holder Object Right Date where
  position := fun h o' k' t' =>
    if o' = o ∧ k' = k ∧ t' = t
    then nextPosition (fun j => r.position j o k t) f h
    else r.position h o' k' t'

/-- At the updated coordinate, the ontology register exposes the exact
holder-level accounting transition. -/
theorem updateRegister_at
    (r : CommonEconomicOntology.OwnershipRegister Holder Object Right Date)
    (f : OwnershipFlows Holder)
    (o : Object) (k : Right) (t : Date) (h : Holder) :
    (updateRegister r f o k t).position h o k t =
      nextPosition (fun j => r.position j o k t) f h := by
  simp [updateRegister]

end CommonOwnershipFlowAccounting

#print axioms CommonOwnershipFlowAccounting.aggregate_nextPosition
#print axioms CommonOwnershipFlowAccounting.aggregate_preserved_by_internal_transfers
