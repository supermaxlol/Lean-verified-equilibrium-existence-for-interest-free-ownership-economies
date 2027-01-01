import CommonEconomicOntology
import CommonOwnershipGrowthBridge
import Mathlib

/-!
# Heterogeneous ownership growth

This module extends common-scale invariance to holder-specific growth.
It makes explicit that ownership shares generally change when holders'
registered positions grow at different rates. The aggregate register and
the normalised distribution remain separate coordinates.
-/

noncomputable section
open scoped BigOperators

namespace CommonHeterogeneousOwnershipGrowth

variable {Holder Object Right Date : Type*} [Fintype Holder]

/-- Apply holder-specific growth to each registered ownership position. -/
def growRegister
    (r : CommonEconomicOntology.OwnershipRegister Holder Object Right Date)
    (g : Holder → Date → ℝ) :
    CommonEconomicOntology.OwnershipRegister Holder Object Right Date where
  position := fun h o k t => g h t * r.position h o k t

/-- Aggregate registered ownership after heterogeneous growth. -/
theorem growRegister_total
    (r : CommonEconomicOntology.OwnershipRegister Holder Object Right Date)
    (g : Holder → Date → ℝ) (o : Object) (k : Right) (t : Date) :
    CommonEconomicOntology.registeredTotal (growRegister r g) o k t =
      ∑ h, g h t * r.position h o k t := by
  rfl

/-- The post-growth ownership share is the holder's grown position divided
by the new aggregate register. This is the exact transition law, with no
assumption that shares are preserved. -/
theorem ownershipShare_after_heterogeneous_growth
    (r : CommonEconomicOntology.OwnershipRegister Holder Object Right Date)
    (g : Holder → Date → ℝ) (o : Object) (k : Right) (t : Date) (h : Holder) :
    CommonEconomicOntology.ownershipShare (growRegister r g) o k t h =
      (g h t * r.position h o k t) /
        (∑ j, g j t * r.position j o k t) := by
  simp [CommonEconomicOntology.ownershipShare, growRegister,
    CommonEconomicOntology.registeredTotal]

/-- If all holders have the same growth factor, the heterogeneous
transition reduces to the common-scale case. -/
theorem growRegister_eq_scaledRegister
    (r : CommonEconomicOntology.OwnershipRegister Holder Object Right Date)
    (g : Holder → Date → ℝ) (c : Date → ℝ)
    (hCommon : ∀ h t, g h t = c t) :
    growRegister r g = CommonOwnershipGrowthBridge.scaledRegister r c := by
  cases r
  simp only [growRegister, CommonOwnershipGrowthBridge.scaledRegister]
  congr 1
  funext h o k t
  rw [hCommon]

/-- Under heterogeneous growth, the aggregate growth factor is the
position-weighted mean of holder-specific growth factors whenever the
initial aggregate register is nonzero. -/
theorem aggregate_growth_factor_eq_weighted_sum
    (r : CommonEconomicOntology.OwnershipRegister Holder Object Right Date)
    (g : Holder → Date → ℝ) (o : Object) (k : Right) (t : Date)
    (hTotal : CommonEconomicOntology.registeredTotal r o k t ≠ 0) :
    (CommonEconomicOntology.registeredTotal (growRegister r g) o k t) /
        CommonEconomicOntology.registeredTotal r o k t =
      (∑ h, g h t * r.position h o k t) /
        CommonEconomicOntology.registeredTotal r o k t := by
  rw [growRegister_total]

end CommonHeterogeneousOwnershipGrowth

#print axioms CommonHeterogeneousOwnershipGrowth.ownershipShare_after_heterogeneous_growth
