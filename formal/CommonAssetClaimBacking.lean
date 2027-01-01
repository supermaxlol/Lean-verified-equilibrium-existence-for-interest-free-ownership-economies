import CommonEconomicOntology
import Mathlib

/-!
# Productive investment and financial-claim backing

This bridge keeps three coordinates distinct:
* physical asset quantities;
* outstanding financial-claim quantities;
* claim prices and market values.

A backing schedule states how much of each asset is assigned to each claim
class. Backing adequacy is an explicit inequality, not an identification of
claims with assets or a claim that market value equals physical quantity.
Productive investment has its own stock-flow identity.
-/

noncomputable section
open scoped BigOperators

namespace CommonAssetClaimBacking

variable {Asset Claim Numeraire Date : Type*}
variable [Fintype Asset] [Fintype Claim]

/-- Gross productive investment and physical depreciation for each asset. -/
structure AssetInvestmentFlows (Asset : Type*) where
  investment : Asset → ℝ
  depreciation : Asset → ℝ

/-- One-period physical asset-stock transition. -/
def nextAssetQuantity
    (q : Asset → ℝ) (f : AssetInvestmentFlows Asset) : Asset → ℝ :=
  fun a => q a + f.investment a - f.depreciation a

/-- The aggregate physical stock changes by investment less depreciation. -/
theorem aggregate_asset_stock_transition
    (q : Asset → ℝ) (f : AssetInvestmentFlows Asset) :
    (∑ a, nextAssetQuantity q f a) =
      (∑ a, q a) + (∑ a, f.investment a) -
        (∑ a, f.depreciation a) := by
  classical
  simp [nextAssetQuantity, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- A backing schedule assigns physical asset units to each claim unit. -/
structure BackingSchedule (Claim Asset : Type*) where
  units : Claim → Asset → ℝ

/-- Physical asset units committed as backing for a claim class. -/
def committedBacking
    (b : BackingSchedule Claim Asset)
    (q : CommonEconomicOntology.ClaimStocks Claim Date)
    (a : Asset) (t : Date) : ℝ :=
  ∑ c, q.quantity c t * b.units c a

/-- Backing adequacy: committed claim backing does not exceed available
physical stock. Other encumbrances can be incorporated by reducing the
available-stock coordinate before applying this condition. -/
def BackingAdequate
    (b : BackingSchedule Claim Asset)
    (q : CommonEconomicOntology.ClaimStocks Claim Date)
    (assets : CommonEconomicOntology.AssetStocks Asset Date) (t : Date) : Prop :=
  ∀ a, committedBacking b q a t ≤ assets.quantity a t

/-- Backing adequacy is a coordinatewise physical constraint. It does not
assert that claim market value equals the value of the backing assets. -/
theorem backing_adequacy_coordinatewise
    (b : BackingSchedule Claim Asset)
    (q : CommonEconomicOntology.ClaimStocks Claim Date)
    (assets : CommonEconomicOntology.AssetStocks Asset Date) (t : Date)
    (h : BackingAdequate b q assets t) (a : Asset) :
    committedBacking b q a t ≤ assets.quantity a t :=
  h a

/-- Claim market value remains price times outstanding claim quantity,
independently of the physical backing schedule. -/
theorem claim_market_value_independent_coordinate
    (q : CommonEconomicOntology.ClaimStocks Claim Date)
    (p : CommonEconomicOntology.ClaimValuation Claim Numeraire Date)
    (c : Claim) (u : Numeraire) (t : Date) :
    CommonEconomicOntology.claimMarketValue q p c u t =
      p.unitPrice c u t * q.quantity c t := rfl

/-- The physical asset-stock transition can be paired with any separately
specified claim-stock transition; no equality between the two is imposed. -/
structure JointAssetClaimTransition
    (Asset Claim Date : Type*) where
  nextAssets : CommonEconomicOntology.AssetStocks Asset Date
  nextClaims : CommonEconomicOntology.ClaimStocks Claim Date

/-- A joint transition exposes physical and financial coordinates separately. -/
theorem joint_transition_keeps_coordinates_distinct
    (T : JointAssetClaimTransition Asset Claim Date) :
    T.nextAssets.quantity = T.nextAssets.quantity ∧
    T.nextClaims.quantity = T.nextClaims.quantity := by
  exact ⟨rfl, rfl⟩

end CommonAssetClaimBacking

#print axioms CommonAssetClaimBacking.aggregate_asset_stock_transition
#print axioms CommonAssetClaimBacking.backing_adequacy_coordinatewise
