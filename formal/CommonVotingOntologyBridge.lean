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

/-- The physical voting coordinate is obtained from the common
normalised ownership share by applying the register-to-capital scale.
No equality between registered ownership and physical capital is assumed. -/
theorem physical_share_factorization
    (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ)
    (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) (i : I)
    (hCapital : kN V ρ z n ≠ 0)
    (hRegister :
      CommonEconomicOntology.registeredTotal (register V a) () () n ≠ 0) :
    (CommonEconomicOntology.ownershipShare (register V a) () () n i) *
      (CommonEconomicOntology.registeredTotal (register V a) () () n /
        kN V ρ z n) =
      CompleteLoopVoteTree.xN V ρ z a n i := by
  unfold CommonEconomicOntology.ownershipShare CompleteLoopVoteTree.xN
  rw [register_total]
  field_simp [hCapital, hRegister]
  <;> ring

/-- The claims voting coordinate is obtained from the same normalised
ownership share using its own claims-value scale. -/
theorem claims_share_factorization
    (V : VTree Nd I κ J) (q : Nd → ℝ → ℝ)
    (z : Plan Nd) (v : Nd → ℝ) (a : I → Nd → ℝ) (n : Nd) (i : I)
    (hClaims : vIn V q v n ≠ 0)
    (hRegister :
      CommonEconomicOntology.registeredTotal (register V a) () () n ≠ 0) :
    (CommonEconomicOntology.ownershipShare (register V a) () () n i) *
      (CommonEconomicOntology.registeredTotal (register V a) () () n /
        vIn V q v n) =
      CoreClaimsTree.xM V q v z a n i := by
  unfold CommonEconomicOntology.ownershipShare CoreClaimsTree.xM
  rw [register_total, CommonOwnershipProjection.incoming_allocation_frameM_eq_frame]
  field_simp [hClaims, hRegister]
  <;> ring

/-- The two legacy voting shares are related by the capital-to-claims
valuation wedge. Their common numerator is preserved, while the two
denominators remain distinct. -/
theorem legacy_shares_from_common_register
    (V : VTree Nd I κ J) (ρ q : Nd → ℝ → ℝ)
    (z : Plan Nd) (v : Nd → ℝ) (a : I → Nd → ℝ) (n : Nd) (i : I)
    (hCapital : kN V ρ z n ≠ 0)
    (hClaims : vIn V q v n ≠ 0) :
    CoreClaimsTree.xM V q v z a n i =
      (kN V ρ z n / vIn V q v n) *
        CompleteLoopVoteTree.xN V ρ z a n i := by
  unfold CoreClaimsTree.xM CompleteLoopVoteTree.xN
  rw [CommonOwnershipProjection.incoming_allocation_frameM_eq_frame]
  field_simp [hCapital, hClaims]
  <;> ring

end CommonVotingOntologyBridge
