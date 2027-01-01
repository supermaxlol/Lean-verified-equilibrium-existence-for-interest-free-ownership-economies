import CommonEconomicOntology
import Mathlib

/-!
# Ownership and productive-growth correspondence

A common proportional growth factor changes the scale of a registered
ownership book but not its normalised ownership shares. The result is
pathwise, so the scale may depend on a realised shock history. It does not
assume that household-specific positions grow at the same rate.
-/

noncomputable section
open scoped BigOperators

namespace CommonOwnershipGrowthBridge

variable {Holder Object Right Date : Type*} [Fintype Holder]

/-- Apply one common positive scale to every holder's position in a
registered ownership book at a given object, right and date. -/
def scaledRegister
    (r : CommonEconomicOntology.OwnershipRegister Holder Object Right Date)
    (c : Date → ℝ) :
    CommonEconomicOntology.OwnershipRegister Holder Object Right Date where
  position := fun h o k t => c t * r.position h o k t

/-- Aggregate registered ownership scales by the same common factor. -/
theorem scaledRegister_total
    (r : CommonEconomicOntology.OwnershipRegister Holder Object Right Date)
    (c : Date → ℝ) (o : Object) (k : Right) (t : Date) :
    CommonEconomicOntology.registeredTotal (scaledRegister r c) o k t =
      c t * CommonEconomicOntology.registeredTotal r o k t := by
  simp [CommonEconomicOntology.registeredTotal, scaledRegister, Finset.mul_sum]

/-- A common positive scale leaves every normalised ownership share
unchanged. The scale can vary by date and by realised path. -/
theorem ownershipShare_invariant_under_common_scale
    (r : CommonEconomicOntology.OwnershipRegister Holder Object Right Date)
    (c : Date → ℝ) (o : Object) (k : Right) (t : Date) (h : Holder)
    (hc : 0 < c t)
    (hTotal : CommonEconomicOntology.registeredTotal r o k t ≠ 0) :
    CommonEconomicOntology.ownershipShare (scaledRegister r c) o k t h =
      CommonEconomicOntology.ownershipShare r o k t h := by
  unfold CommonEconomicOntology.ownershipShare
  rw [scaledRegister_total]
  field_simp [ne_of_gt hc, hTotal]

/-- The aggregate scale is observable even though normalised shares are
invariant: this identity records the distinction between book size and
ownership distribution. -/
theorem scaled_total_ratio
    (r : CommonEconomicOntology.OwnershipRegister Holder Object Right Date)
    (c : Date → ℝ) (o : Object) (k : Right) (t : Date) :
    CommonEconomicOntology.registeredTotal (scaledRegister r c) o k t =
      c t * CommonEconomicOntology.registeredTotal r o k t :=
  scaledRegister_total r c o k t

end CommonOwnershipGrowthBridge

#print axioms CommonOwnershipGrowthBridge.ownershipShare_invariant_under_common_scale
