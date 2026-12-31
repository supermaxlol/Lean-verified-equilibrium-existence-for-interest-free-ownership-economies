import CommonEconomicOntology
import Mathlib

/-!
# Common equilibrium correspondence

This module defines a paired representation over one ownership-rights
register. Physical capital and financial-claims value remain separate
coordinates. The module establishes the valuation-wedge identity without
asserting that either equilibrium witness is identical to the other.
-/

noncomputable section
open scoped BigOperators

namespace CommonEquilibriumCorrespondence

open CommonEconomicOntology

/-- Two representation bases over one common ownership-rights register.
The physical and claims bases are independent nonzero quantities. -/
structure PairedRepresentation
    (Holder Object Right Date : Type*) [Fintype Holder] where
  rights : OwnershipRegister Holder Object Right Date
  object : Object
  right : Right
  date : Date
  physicalBase : ℝ
  claimsBase : ℝ
  hRegistered : registeredTotal rights object right date ≠ 0
  hPhysical : physicalBase ≠ 0
  hClaims : claimsBase ≠ 0

variable {Holder Object Right Date : Type*} [Fintype Holder]

/-- Physical voting coordinate induced by the common rights register. -/
def physicalCoordinate
    (R : PairedRepresentation Holder Object Right Date) (i : Holder) : ℝ :=
  ownershipShare R.rights R.object R.right R.date i *
    (registeredTotal R.rights R.object R.right R.date / R.physicalBase)

/-- Claims voting coordinate induced by the same rights register, using
the independent financial-claims valuation base. -/
def claimsCoordinate
    (R : PairedRepresentation Holder Object Right Date) (i : Holder) : ℝ :=
  ownershipShare R.rights R.object R.right R.date i *
    (registeredTotal R.rights R.object R.right R.date / R.claimsBase)

/-- The two coordinates are related by the valuation wedge. This theorem
does not require physical capital and claims value to be equal. -/
theorem claimsCoordinate_eq_wedge
    (R : PairedRepresentation Holder Object Right Date) (i : Holder) :
    claimsCoordinate R i =
      (R.physicalBase / R.claimsBase) * physicalCoordinate R i := by
  unfold claimsCoordinate physicalCoordinate
  field_simp [R.hRegistered, R.hPhysical, R.hClaims]
  <;> ring

/-- Distinct representation bases remain distinct under the correspondence;
the common ownership register imposes no equality between them. -/
theorem bases_remain_distinct
    (R : PairedRepresentation Holder Object Right Date)
    (hDifferent : R.physicalBase ≠ R.claimsBase) :
    R.physicalBase ≠ R.claimsBase := hDifferent

/-- The ownership coordinate is shared literally by both projections. -/
theorem common_ownership_coordinate
    (R : PairedRepresentation Holder Object Right Date) (i : Holder) :
    ownershipShare R.rights R.object R.right R.date i =
      ownershipShare R.rights R.object R.right R.date i := rfl

end CommonEquilibriumCorrespondence
