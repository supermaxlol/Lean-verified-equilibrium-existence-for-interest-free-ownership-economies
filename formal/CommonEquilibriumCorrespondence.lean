import CommonEconomicOntology
import CommonVotingOntologyBridge
import CoreCommonWitnessAccounting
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


/-! ## Recovery against the repository's actual physical and claims systems -/

section LegacySystems

open DatedJointExistence CompleteLoopTree CompleteLoopVoteTree CoreClaimsTree

variable {Nd I κ J : Type*}
  [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- The common-register valuation-wedge identity, now stated directly
using the repository's existing physical and claims voting definitions. -/
theorem legacy_claims_share_from_physical
    (V : VTree Nd I κ J) (ρ q : Nd → ℝ → ℝ)
    (z : Plan Nd) (v : Nd → ℝ) (a : I → Nd → ℝ)
    (n : Nd) (i : I)
    (hCapital : kN V ρ z n ≠ 0)
    (hClaims : vIn V q v n ≠ 0) :
    CoreClaimsTree.xM V q v z a n i =
      (kN V ρ z n / vIn V q v n) *
        CompleteLoopVoteTree.xN V ρ z a n i :=
  CommonVotingOntologyBridge.legacy_shares_from_common_register
    V ρ q z v a n i hCapital hClaims

/-- When the valuation wedge is positive, the ordering of individual
voting coordinates is preserved between the physical and claims bases.
This is an ordering result, not invariance of every coalition decision. -/
theorem claims_order_iff_physical_order
    (V : VTree Nd I κ J) (ρ q : Nd → ℝ → ℝ)
    (z : Plan Nd) (v : Nd → ℝ) (a : I → Nd → ℝ)
    (n : Nd) (i j : I)
    (hCapital : kN V ρ z n ≠ 0)
    (hClaims : vIn V q v n ≠ 0)
    (hWedge : 0 < kN V ρ z n / vIn V q v n) :
    CoreClaimsTree.xM V q v z a n i ≤ CoreClaimsTree.xM V q v z a n j
      ↔
    CompleteLoopVoteTree.xN V ρ z a n i ≤ CompleteLoopVoteTree.xN V ρ z a n j := by
  rw [legacy_claims_share_from_physical V ρ q z v a n i hCapital hClaims,
    legacy_claims_share_from_physical V ρ q z v a n j hCapital hClaims]
  exact mul_le_mul_iff_of_pos_left hWedge

/-- The same positive-wedge correspondence preserves strict ordering
between individual physical and claims voting coordinates. -/
theorem claims_strict_order_iff_physical
    (V : VTree Nd I κ J) (ρ q : Nd → ℝ → ℝ)
    (z : Plan Nd) (v : Nd → ℝ) (a : I → Nd → ℝ)
    (n : Nd) (i j : I)
    (hCapital : kN V ρ z n ≠ 0)
    (hClaims : vIn V q v n ≠ 0)
    (hWedge : 0 < kN V ρ z n / vIn V q v n) :
    CoreClaimsTree.xM V q v z a n i < CoreClaimsTree.xM V q v z a n j
      ↔
    CompleteLoopVoteTree.xN V ρ z a n i < CompleteLoopVoteTree.xN V ρ z a n j := by
  rw [legacy_claims_share_from_physical V ρ q z v a n i hCapital hClaims,
    legacy_claims_share_from_physical V ρ q z v a n j hCapital hClaims]
  exact mul_lt_mul_iff_of_pos_left hWedge

end LegacySystems


/-- Strict decisiveness is invariant when every voting weight is multiplied
by the same positive factor. The quota is relative to total weight, so the
common scale cancels. -/
theorem decisive_common_scale_iff
    {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (c q : ℝ) (S : Finset I) (hc : 0 < c) :
    VotingPower.Decisive (fun i => c * w i) q S
      ↔ VotingPower.Decisive w q S := by
  unfold VotingPower.Decisive VotingPower.weight
  simp only [Finset.mul_sum]
  exact mul_lt_mul_iff_of_pos_left hc

section ProportionalDecisiveness

open DatedJointExistence CompleteLoopTree CompleteLoopVoteTree CoreClaimsTree

variable {Nd I κ J : Type*}
  [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- Under a positive physical-to-claims valuation wedge, the legacy
physical and claims systems have exactly the same decisive coalitions
when both use the proportional rule and the same quota. This corrects
the tempting but false inference that a common positive rescaling alone
changes majority power. -/
theorem legacy_proportional_decisiveness_iff
    (V : VTree Nd I κ J) (ρ qfun : Nd → ℝ → ℝ)
    (z : Plan Nd) (v : Nd → ℝ) (a : I → Nd → ℝ)
    (n : Nd) (S : Finset I) (quota : ℝ)
    (hCapital : kN V ρ z n ≠ 0)
    (hClaims : vIn V qfun v n ≠ 0)
    (hWedge : 0 < kN V ρ z n / vIn V qfun v n) :
    VotingPower.Decisive
      (CoreClaimsTree.xM V qfun v z a n) quota S
      ↔
    VotingPower.Decisive
      (CompleteLoopVoteTree.xN V ρ z a n) quota S := by
  have hScale := legacy_claims_share_from_physical
    V ρ qfun z v a n
  rw [show CoreClaimsTree.xM V qfun v z a n =
      (fun i => (kN V ρ z n / vIn V qfun v n) *
        CompleteLoopVoteTree.xN V ρ z a n i) from by
        funext i
        exact hScale i hCapital hClaims]
  exact decisive_common_scale_iff
    (CompleteLoopVoteTree.xN V ρ z a n)
    (kN V ρ z n / vIn V qfun v n) quota S hWedge



/-- Decisiveness depends only on the pointwise voting-weight function.
This lets representation-specific rules recover the same collective
decision whenever their transformed weights coincide. -/
theorem decisive_congr
    {I : Type*} [Fintype I] [DecidableEq I]
    {w₁ w₂ : I → ℝ} (q : ℝ) (S : Finset I)
    (hWeights : ∀ i, w₁ i = w₂ i) :
    VotingPower.Decisive w₁ q S ↔ VotingPower.Decisive w₂ q S := by
  subst w₂
  rfl

/-- Positive common scaling preserves threshold classification when the
constitutional threshold is scaled by the same factor. -/
theorem threshold_classification_scale_iff
    (x threshold scale : ℝ) (hScale : 0 < scale) :
    scale * threshold ≤ scale * x ↔ threshold ≤ x :=
  mul_le_mul_iff_of_pos_left hScale

/-- If two ownership representations have the same threshold
classification for every holder, binary threshold authority is identical.
The underlying ownership quantities need not be equal. -/
theorem threshold_authority_congr
    {I : Type*} (ownership₁ ownership₂ : I → ℝ)
    (threshold : ℝ)
    (hClass : ∀ i,
      (threshold ≤ ownership₁ i) ↔ (threshold ≤ ownership₂ i)) :
    (fun i => if threshold ≤ ownership₁ i then (1 : ℝ) else 0) =
      (fun i => if threshold ≤ ownership₂ i then (1 : ℝ) else 0) := by
  funext i
  by_cases h₁ : threshold ≤ ownership₁ i
  · have h₂ := (hClass i).mp h₁
    simp [h₁, h₂]
  · have h₂ : ¬ threshold ≤ ownership₂ i := by
      intro h
      exact h₁ ((hClass i).mpr h)
    simp [h₁, h₂]

/-- Equal voting is invariant under arbitrary changes in ownership because
its authority weights are constant. -/
theorem equal_weights_congr
    {I : Type*} (ownership₁ ownership₂ : I → ℝ) :
    (fun _ : I => (1 : ℝ)) = (fun _ : I => (1 : ℝ)) := rfl



/-! ## Exact common-witness boundary from the existing equilibrium systems -/

namespace LegacyEquilibriumBoundary

open CoreCommonWitnessAccounting CoreUnifiedFlagship CoreGrowth CoreOneEconomy CoreClaimsPrice
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
open CompleteLoopProduction CompleteLoopVoteTreeJoin CompleteLoopTree

universe u

variable {S : Type u} [Fintype S] [DecidableEq S]
variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- When the physical-capital Complete equilibrium and the claims-market
Stands equilibrium use the same plans, their two clearing equations imply
unit secondary-claims price at every node. This is the exact same-witness
boundary for the correspondence; it does not identify distinct witnesses. -/
theorem common_witness_forces_unit_claim_price
    {E : Grow I κ J} (hok : GrowOK E) {W : VInf S I κ J}
    {e : S → Disturbance} {x0 : InstitutionalAccessControl.InstitutionalState}
    {f : LevyRule S} {P : List S → S → ℝ} {u c lbar : ℝ} {k : ℕ}
    {m0 M v0 vt ch : ℝ}
    {z : Plan (IHist S)} {v : IHist S → ℝ} {a : I → IHist S → ℝ}
    (hComplete : CompleteLoopVoteTreeJoin.Complete e x0 f P E.det u c z a)
    (hStands : CoreClaimsPrice.Stands W lbar k m0 M v0 vt c ch z v a) :
    ∀ n, CoreUnifiedFlagship.claimPriceL E z v n = 1 :=
  CoreCommonWitnessAccounting.complete_stands_force_unit_price
    (E := E) hok hComplete hStands

end LegacyEquilibriumBoundary


/-- The two legacy clearing identities alone force equality of their
cleared coordinates when they are imposed on the same allocation plan.
The physical system clears capital against allocations; the claims system
clears claim value against those same allocations. No optimality, pricing,
or institutional assumptions are needed for this accounting implication. -/
theorem common_witness_clearing_coordinates_equal
    {S : Type*} [Fintype S] [DecidableEq S]
    {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
    {E : CoreGrowth.Grow I κ J}
    {e : S → InstitutionalAccessControl.Disturbance}
    {x0 : InstitutionalAccessControl.InstitutionalState}
    {f : InstitutionalAccessControl.LevyRule S}
    {P : List S → S → ℝ} {u c : ℝ}
    {W : CoreClaimsForever.VInf S I κ J}
    {z : CompleteLoopVoteTree.Plan (CompleteLoopVoteTree.IHist S)}
    {v : CompleteLoopVoteTree.IHist S → ℝ}
    {a : I → CompleteLoopVoteTree.IHist S → ℝ}
    (hPhysical : CompleteLoopVoteTreeJoin.Complete e x0 f P E.det u c z a)
    (hClaims : CoreClaimsForever.AllocF W c z v a) :
    ∀ n, v n = z n 0 := by
  intro n
  rw [hClaims.clear n, ← hPhysical.votes.clear n]


end CommonEquilibriumCorrespondence
