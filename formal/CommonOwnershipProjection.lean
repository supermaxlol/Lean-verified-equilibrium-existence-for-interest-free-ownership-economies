import CommonEconomicOntology
import CompleteLoopVoteTree
import CoreClaimsTree

/-!
# Common ownership projections

The physical-capital and claims-market voting coordinates use the same
incoming household allocation when the underlying tree, primitives, plan and
saving allocation are shared. Their denominators remain distinct.
-/

noncomputable section

open DatedJointExistence CompleteLoopTree CompleteLoopVoteTree CoreClaimsTree
open CrraGeneralSigma

namespace CommonOwnershipProjection

variable {Nd I κ J : Type*}
  [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- Incoming allocations are identical in the physical and claims
representations. The claims representation changes the financing constraint
in the household frame, but the incoming-allocation reader depends only on
the tree and initial endowment, both of which are preserved. -/
theorem incoming_allocation_frameM_eq_frame
    (V : VTree Nd I κ J) (a : I → Nd → ℝ) (n : Nd) (j : I) :
    CompleteLoopTree.ain
        (CoreClaimsTree.frameM V (fun i => crraUtility (V.σ i)))
        j (a j) n
      =
    CompleteLoopTree.ain
        (CompleteLoopVoteTree.frame V (fun i => crraUtility (V.σ i)))
        j (a j) n := by
  cases hpar : V.tr.par n <;>
    simp [CompleteLoopTree.ain, CoreClaimsTree.frameM,
      CompleteLoopVoteTree.frame, hpar]

/-- Exact relation between the two existing voting-share definitions.
The incoming allocation is common, while the physical-capital and claims
bases are kept separate. -/
theorem claimsShare_eq_capital_to_claims_mul_physicalShare
    (V : VTree Nd I κ J) (ρ q : Nd → ℝ → ℝ)
    (z : Plan Nd) (v : Nd → ℝ) (a : I → Nd → ℝ)
    (n : Nd) (j : I)
    (hCapital : kN V ρ z n ≠ 0)
    (hClaims : vIn V q v n ≠ 0) :
    CoreClaimsTree.xM V q v z a n j
      =
    (kN V ρ z n / vIn V q v n) *
      CompleteLoopVoteTree.xN V ρ z a n j := by
  unfold CoreClaimsTree.xM CompleteLoopVoteTree.xN
  rw [incoming_allocation_frameM_eq_frame]
  field_simp [hCapital, hClaims]
  <;> ring

/-- At the root, both denominator systems use the same initial capital.
Consequently, their voting shares agree whenever initial capital is
nonzero. -/
theorem root_claimsShare_eq_physicalShare
    (V : VTree Nd I κ J) (ρ q : Nd → ℝ → ℝ)
    (z : Plan Nd) (v : Nd → ℝ) (a : I → Nd → ℝ)
    (n : Nd) (hRoot : V.tr.par n = none)
    (hK0 : V.P.K0 ≠ 0) (j : I) :
    CoreClaimsTree.xM V q v z a n j
      =
    CompleteLoopVoteTree.xN V ρ z a n j := by
  have hCapital : kN V ρ z n ≠ 0 := by
    simpa [CompleteLoopVoteTree.kN, hRoot] using hK0
  have hClaims : vIn V q v n ≠ 0 := by
    simpa [CoreClaimsTree.vIn, hRoot] using hK0
  rw [claimsShare_eq_capital_to_claims_mul_physicalShare
    V ρ q z v a n j hCapital hClaims]
  simp [CompleteLoopVoteTree.kN, CoreClaimsTree.vIn, hRoot]

end CommonOwnershipProjection
