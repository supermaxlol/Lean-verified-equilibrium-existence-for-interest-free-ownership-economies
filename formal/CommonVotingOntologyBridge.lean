import CommonEconomicOntology
import CommonOwnershipProjection
import CompleteLoopVoteTree
import CoreClaimsTree
import Mathlib

/-!
# Shared ownership register for physical and claims voting systems

The two legacy voting systems have a common incoming-allocation numerator,
but distinct denominators. This module embeds that numerator once in the
common ontology and proves each legacy coordinate as a conditional
normalisation of the same register. It does not assert that physical capital
equals claims value.
-/

noncomputable section
open scoped BigOperators
open DatedJointExistence CompleteLoopTree CompleteLoopVoteTree CompleteLoopVoteTree CoreClaimsTree
open CrraGeneralSigma

namespace CommonVotingOntologyBridge

variable {Nd I κ J : Type*}
  [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- One ownership register built from the common incoming allocation. -/
def register
    (V : VTree Nd I κ J) (a : I → Nd → ℝ) :
    CommonEconomicOntology.OwnershipRegister I Unit Unit Nd where
  position := fun i _ _ n =>
    CompleteLoopTree.ain
      (CompleteLoopVoteTree.frame V (fun j => crraUtility (V.σ j)))
      i (a i) n

/-- The aggregate of the common register is its total incoming allocation. -/
theorem register_total
    (V : VTree Nd I κ J) (a : I → Nd → ℝ) (n : Nd) :
    CommonEconomicOntology.registeredTotal (register V a) () () n =
      ∑ i, CompleteLoopTree.ain
        (CompleteLoopVoteTree.frame V (fun j => crraUtility (V.σ j)))
        i (a i) n := by
  simp [CommonEconomicOntology.registeredTotal, register]

/-- Physical-capital voting shares are the physical-denominator projection
of the common incoming-ownership register. -/
theorem physical_share_projection
    (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ)
    (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) (i : I)
    (hTotal :
      CommonEconomicOntology.registeredTotal (register V a) () () n =
        kN V ρ z n) :
    CommonEconomicOntology.ownershipShare (register V a) () () n i =
      CompleteLoopVoteTree.xN V ρ z a n i := by
  unfold CommonEconomicOntology.ownershipShare CompleteLoopVoteTree.xN
  rw [register_total, hTotal]

/-- Claims-market voting shares are the claims-denominator projection of
the same register. The incoming-allocation identity bridges the two legacy
numerator readers. -/
theorem claims_share_projection
    (V : VTree Nd I κ J) (ρ q : Nd → ℝ → ℝ)
    (z : Plan Nd) (v : Nd → ℝ) (a : I → Nd → ℝ) (n : Nd) (i : I)
    (hTotal :
      CommonEconomicOntology.registeredTotal (register V a) () () n =
        vIn V q v n) :
    CommonEconomicOntology.ownershipShare (register V a) () () n i =
      CoreClaimsTree.xM V q v z a n i := by
  unfold CommonEconomicOntology.ownershipShare CoreClaimsTree.xM
  rw [register_total, CommonOwnershipProjection.incoming_allocation_frameM_eq_frame]
  rw [hTotal]

/-- The two legacy voting shares are related by the valuation/base wedge.
The common register supplies the numerator, while the denominators remain
separate economic quantities. -/
theorem legacy_shares_from_common_register
    (V : VTree Nd I κ J) (ρ q : Nd → ℝ → ℝ)
    (z : Plan Nd) (v : Nd → ℝ) (a : I → Nd → ℝ) (n : Nd) (i : I)
    (hCapital :
      CommonEconomicOntology.registeredTotal (register V a) () () n =
        kN V ρ z n)
    (hClaims :
      CommonEconomicOntology.registeredTotal (register V a) () () n =
        vIn V q v n) :
    CoreClaimsTree.xM V q v z a n i =
      (kN V ρ z n / vIn V q v n) *
        CompleteLoopVoteTree.xN V ρ z a n i := by
  rw [← claims_share_projection V ρ q z v a n i hClaims,
      ← physical_share_projection V ρ z a n i hCapital]
  unfold CommonEconomicOntology.ownershipShare
  by_cases hzero :
      CommonEconomicOntology.registeredTotal (register V a) () () n = 0
  · simp [hzero]
  · field_simp [hzero, hCapital, hClaims]
    <;> ring

end CommonVotingOntologyBridge
