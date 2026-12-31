import CommonEconomicOntology
import CanonicalState
import CycleGovernance
import Mathlib

/-!
# Canonical-state bridge to the common economic ontology

This bridge embeds the productive-asset and ownership coordinates of the
existing canonical state into the common ontology. Household resources,
reserves and the protection pool are retained as separate coordinates.
Claims and institutional authority are not fabricated where the source
canonical state does not yet supply them.
-/

noncomputable section
open scoped BigOperators

namespace CommonCanonicalStateBridge

variable {H J S : Type*}
  [Fintype H] [Fintype J] [Fintype S] [Nonempty H]
  {N : J → ℝ}

/-- The canonical ownership register represented in the ontology. -/
def ownershipRegister (s : CanonicalState.State H J N) :
    CommonEconomicOntology.OwnershipRegister H J Unit Unit where
  position := fun i j _ _ => s.ownership i j

/-- Productive supply is represented as the physical asset-stock coordinate.
This is the model's supplied productive capacity, not household resources. -/
def assetStocks :
    CommonEconomicOntology.AssetStocks J Unit where
  quantity := fun j _ => N j

/-- A lossless view retaining the canonical coordinates that do not belong
to the asset and ownership fields of the base ontology. -/
structure CanonicalStateView where
  assets : CommonEconomicOntology.AssetStocks J Unit
  ownership : CommonEconomicOntology.OwnershipRegister H J Unit Unit
  householdResources : H → ℝ
  enterpriseReserves : J → ℝ
  protectionPool : ℝ

/-- The existing canonical state mapped into the common typed coordinates. -/
def view (s : CanonicalState.State H J N) : CanonicalStateView (H := H) (J := J) where
  assets := assetStocks
  ownership := ownershipRegister s
  householdResources := s.resources
  enterpriseReserves := s.reserve
  protectionPool := s.pool

/-- The aggregate registered ownership of each enterprise equals its
productive supply, by the canonical state's admissibility invariant. -/
theorem registeredTotal_eq_supply
    (s : CanonicalState.State H J N) (j : J) :
    CommonEconomicOntology.registeredTotal (ownershipRegister s) j () ()
      = N j := by
  simp [CommonEconomicOntology.registeredTotal, ownershipRegister]
  exact s.admissible.clears j

/-- The ontology's normalised ownership coordinate recovers the canonical
model's existing ownership share. -/
theorem ontologyShare_eq_canonicalShare
    (s : CanonicalState.State H J N) (j : J) (i : H)
    (hN : 0 < N j) :
    CommonEconomicOntology.ownershipShare (ownershipRegister s) j () () i
      = CycleGovernance.share (N j) (fun i => s.ownership i j) i := by
  unfold CommonEconomicOntology.ownershipShare CycleGovernance.share
  rw [registeredTotal_eq_supply s j]

/-- Non-negativity of the ontology share is inherited from canonical
admissibility and positive productive supply. -/
theorem ontologyShare_nonneg
    (s : CanonicalState.State H J N) (j : J) (i : H)
    (hN : 0 < N j) :
    0 ≤ CommonEconomicOntology.ownershipShare (ownershipRegister s) j () () i := by
  rw [ontologyShare_eq_canonicalShare s j i hN]
  exact CycleGovernance.share_nonneg hN
    (fun i => s.admissible.a0_nonneg i j) i

/-- The ontology's ownership shares sum to one, recovering the canonical
model's distribution theorem. -/
theorem ontologyShare_sum_eq_one
    (s : CanonicalState.State H J N) (j : J)
    (hN : 0 < N j) :
    (∑ i, CommonEconomicOntology.ownershipShare (ownershipRegister s) j () () i) = 1 := by
  rw [show (fun i => CommonEconomicOntology.ownershipShare
      (ownershipRegister s) j () () i) =
      (fun i => CycleGovernance.share (N j) (fun i => s.ownership i j) i) by
        funext i
        exact ontologyShare_eq_canonicalShare s j i hN]
  exact CycleGovernance.share_sum hN _ (s.admissible.clears j)

/-- The bridge preserves household resources, reserves and pool exactly;
it does not conflate these stocks with productive supply or claim value. -/
theorem view_preserves_coordinates
    (s : CanonicalState.State H J N) :
    (view s).householdResources = s.resources ∧
    (view s).enterpriseReserves = s.reserve ∧
    (view s).protectionPool = s.pool := by
  exact ⟨rfl, rfl, rfl⟩

/-- The common view commutes with the canonical one-step ownership update:
the next ownership register is exactly the equilibrium allocation selected
by the existing canonical market interface. -/
theorem view_step_ownership
    (hN : ∀ j, 0 < N j)
    (x : CanonicalState.Inputs H J S)
    (s : CanonicalState.State H J N) :
    (view (CanonicalState.step hN x s)).ownership.position
      = fun i j _ _ => (CanonicalState.market hN x s).2.2 i j := by
  funext i j r t
  cases r
  cases t
  exact CanonicalState.step_ownership hN x s ▸ rfl

/-- Household-resource coordinates of the ontology view follow the
canonical resource transition exactly. -/
theorem view_step_resources
    (hN : ∀ j, 0 < N j)
    (x : CanonicalState.Inputs H J S)
    (s : CanonicalState.State H J N) :
    (view (CanonicalState.step hN x s)).householdResources
      = CanonicalState.next x.income (CanonicalState.netOf x s)
          (CanonicalState.market hN x s).2.2 := by
  exact CanonicalState.step_resources hN x s

/-- Enterprise reserves are carried forward as their own state coordinate. -/
theorem view_step_reserves
    (hN : ∀ j, 0 < N j)
    (x : CanonicalState.Inputs H J S)
    (s : CanonicalState.State H J N) :
    (view (CanonicalState.step hN x s)).enterpriseReserves = x.nextReserve := rfl

/-- The protection pool is carried forward independently of productive
assets and household resources. -/
theorem view_step_pool
    (hN : ∀ j, 0 < N j)
    (x : CanonicalState.Inputs H J S)
    (s : CanonicalState.State H J N) :
    (view (CanonicalState.step hN x s)).protectionPool = x.nextPool := rfl

/-- The productive-capacity coordinate remains the supplied physical stock
through this transition. The model does not endogenise that capacity here. -/
theorem view_step_assets
    (hN : ∀ j, 0 < N j)
    (x : CanonicalState.Inputs H J S)
    (s : CanonicalState.State H J N) :
    (view (CanonicalState.step hN x s)).assets.quantity = fun j _ => N j := rfl


/-- Integrated transition-commutation theorem.

The canonical transition and the ontology view commute on every coordinate
currently represented by the canonical model: productive capacity,
ownership, household resources, enterprise reserves and the protection pool.
This packages the coordinate lemmas into one preservation result without
inventing claim stocks, prices or institutional variables absent from the
source state. -/
theorem view_step_commutes
    (hN : ∀ j, 0 < N j)
    (x : CanonicalState.Inputs H J S)
    (s : CanonicalState.State H J N) :
    (view (CanonicalState.step hN x s)).assets.quantity =
        (view s).assets.quantity ∧
    (view (CanonicalState.step hN x s)).ownership.position =
        fun i j _ _ => (CanonicalState.market hN x s).2.2 i j ∧
    (view (CanonicalState.step hN x s)).householdResources =
        CanonicalState.next x.income (CanonicalState.netOf x s)
          (CanonicalState.market hN x s).2.2 ∧
    (view (CanonicalState.step hN x s)).enterpriseReserves =
        x.nextReserve ∧
    (view (CanonicalState.step hN x s)).protectionPool =
        x.nextPool := by
  exact ⟨view_step_assets hN x s,
    view_step_ownership hN x s,
    view_step_resources hN x s,
    view_step_reserves hN x s,
    view_step_pool hN x s⟩

/-- The ontology view preserves the canonical productive-ownership
conservation invariant at every state, not merely at the initial state. -/
theorem view_preserves_ownership_conservation
    (s : CanonicalState.State H J N) (j : J) :
    CommonEconomicOntology.registeredTotal (view s).ownership j () ()
      = (view s).assets.quantity j () := by
  rw [show (view s).ownership = ownershipRegister s by rfl]
  rw [show (view s).assets = assetStocks (H := H) (J := J) (N := N) by rfl]
  exact registeredTotal_eq_supply s j


end CommonCanonicalStateBridge
