import GrowingState
import CommonEconomicOntology
import Mathlib

/-!
# Growing canonical state to common ontology bridge

This module reuses the existing GrowingState issuance transition. It does
not introduce a second issuance mechanism. The ontology view records the
growing physical-unit coordinate and the corresponding ownership register,
and proves that the existing transition is represented coordinate by
coordinate.
-/

noncomputable section
open scoped BigOperators

namespace CommonGrowingStateBridge

open GrowingState

variable {H J S : Type*}
variable [Fintype H] [Fintype J] [Fintype S] [Nonempty H]

/-- Physical productive units carried by the existing growing state. -/
def assetStocks (g : GState H J) :
    CommonEconomicOntology.AssetStocks J Unit where
  quantity := fun j _ => g.N j

/-- Ownership positions carried by the existing growing state. -/
def ownershipRegister (g : GState H J) :
    CommonEconomicOntology.OwnershipRegister H J Unit Unit where
  position := fun i j _ _ => g.s.ownership i j

/-- The part of the common ontology view supplied by GrowingState. -/
structure GrowingStateView where
  assets : CommonEconomicOntology.AssetStocks J Unit
  ownership : CommonEconomicOntology.OwnershipRegister H J Unit Unit
  householdResources : H → ℝ
  enterpriseReserves : J → ℝ
  protectionPool : ℝ

/-- Embed the existing growing state without identifying physical units
with financial claims or adding absent valuation coordinates. -/
def view (g : GState H J) : GrowingStateView (H := H) (J := J) where
  assets := assetStocks g
  ownership := ownershipRegister g
  householdResources := g.s.resources
  enterpriseReserves := g.s.reserve
  protectionPool := g.s.pool

/-- Existing canonical admissibility gives exact ownership-to-capacity
conservation in the common ontology representation. -/
theorem view_preserves_ownership_conservation
    (g : GState H J) (j : J) :
    CommonEconomicOntology.registeredTotal (view g).ownership j () ()
      = (view g).assets.quantity j () := by
  simpa [view, ownershipRegister, assetStocks,
    CommonEconomicOntology.registeredTotal] using g.s.admissible.clears j

/-- The physical coordinate after issuance is exactly the existing
GrowingState unit transition. -/
theorem view_issue_assets
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (g : GState H J) :
    (view (issue γ lam hγ hl0 hl1 g)).assets.quantity =
      fun j _ => (1 + γ) * g.N j := rfl

/-- The ownership coordinate after issuance is exactly the existing
holder-level allocation transition. -/
theorem view_issue_ownership
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (g : GState H J) :
    (view (issue γ lam hγ hl0 hl1 g)).ownership.position =
      fun i j _ _ => g.s.ownership i j + alloc γ lam g i j := rfl

/-- Issuance preserves the common ontology's ownership-capacity
conservation invariant. -/
theorem view_issue_preserves_conservation
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (g : GState H J) (j : J) :
    CommonEconomicOntology.registeredTotal
        (view (issue γ lam hγ hl0 hl1 g)).ownership j () ()
      = (view (issue γ lam hγ hl0 hl1 g)).assets.quantity j () :=
  view_preserves_ownership_conservation (issue γ lam hγ hl0 hl1 g) j

/-- Issuance leaves the non-ownership canonical coordinates unchanged,
exactly as specified by the existing GrowingState transition. -/
theorem view_issue_preserves_other_coordinates
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (g : GState H J) :
    (view (issue γ lam hγ hl0 hl1 g)).householdResources = (view g).householdResources ∧
    (view (issue γ lam hγ hl0 hl1 g)).enterpriseReserves = (view g).enterpriseReserves ∧
    (view (issue γ lam hγ hl0 hl1 g)).protectionPool = (view g).protectionPool := by
  exact ⟨rfl, rfl, rfl⟩

/-- The ontology share after issuance is the already-derived share law
from GrowingState, not a separately postulated update. -/
theorem view_issue_share
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (g : GState H J) (j : J) (i : H) :
    CommonEconomicOntology.ownershipShare
        (view (issue γ lam hγ hl0 hl1 g)).ownership j () () i
      = ShareConvergence.step γ lam (Fintype.card H)
          (CommonEconomicOntology.ownershipShare (view g).ownership j () () i) := by
  simpa [view, ownershipRegister, CommonEconomicOntology.ownershipShare,
    CommonEconomicOntology.registeredTotal, sh] using
    issue_share hγ hl0 hl1 g j i

/-- Integrated issuance commutation: the ontology view preserves the
existing asset and ownership transition, its conservation invariant, and
the unchanged resource/reserve/protection coordinates. -/
theorem view_issue_commutes
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (g : GState H J) :
    (view (issue γ lam hγ hl0 hl1 g)).assets.quantity =
        fun j _ => (1 + γ) * g.N j ∧
    (view (issue γ lam hγ hl0 hl1 g)).ownership.position =
        fun i j _ _ => g.s.ownership i j + alloc γ lam g i j ∧
    (view (issue γ lam hγ hl0 hl1 g)).householdResources = g.s.resources ∧
    (view (issue γ lam hγ hl0 hl1 g)).enterpriseReserves = g.s.reserve ∧
    (view (issue γ lam hγ hl0 hl1 g)).protectionPool = g.s.pool := by
  exact ⟨view_issue_assets hγ hl0 hl1 g,
    view_issue_ownership hγ hl0 hl1 g,
    rfl, rfl, rfl⟩

end CommonGrowingStateBridge

#print axioms CommonGrowingStateBridge.view_preserves_ownership_conservation
#print axioms CommonGrowingStateBridge.view_issue_preserves_conservation
#print axioms CommonGrowingStateBridge.view_issue_share
#print axioms CommonGrowingStateBridge.view_issue_commutes
