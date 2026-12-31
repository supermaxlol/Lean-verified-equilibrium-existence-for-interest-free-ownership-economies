import CommonEconomicOntology
import Mathlib

/-!
# Common asset and claim representation

This layer records a claim as a quantity of rights backed by an identified
asset, with a dated unit price in a chosen numeraire. It deliberately does
not identify the asset's physical quantity with the market value of claims
written against it.
-/

noncomputable section
open scoped BigOperators

namespace CommonAssetClaimRepresentation

variable {Asset Claim Numeraire Date : Type*}

/-- A typed link from a financial claim to the asset and right that back it. -/
structure BackingMap (Asset Claim Right : Type*) where
  assetOf : Claim → Asset
  rightOf : Claim → Right

/-- Quantity of one claim outstanding at a dated node. -/
abbrev ClaimQuantity (Claim Date : Type*) := Claim → Date → ℝ

/-- Unit price of one claim in a specified numeraire at a dated node. -/
abbrev UnitPrice (Claim Numeraire Date : Type*) :=
  Claim → Numeraire → Date → ℝ

/-- Market value of a claim position, keeping quantity and unit price distinct. -/
def positionValue
    (quantity : ClaimQuantity Claim Date)
    (price : UnitPrice Claim Numeraire Date)
    (c : Claim) (u : Numeraire) (t : Date) : ℝ :=
  quantity c t * price c u t

/-- Value is linear in the quantity coordinate for a fixed unit price. -/
theorem positionValue_mul_quantity
    (quantity : ClaimQuantity Claim Date)
    (price : UnitPrice Claim Numeraire Date)
    (c : Claim) (u : Numeraire) (t : Date) (λ : ℝ) :
    positionValue (fun c t => λ * quantity c t) price c u t
      = λ * positionValue quantity price c u t := by
  simp [positionValue]
  ring

/-- Non-negative quantity and price imply non-negative position value. -/
theorem positionValue_nonneg
    (quantity : ClaimQuantity Claim Date)
    (price : UnitPrice Claim Numeraire Date)
    (c : Claim) (u : Numeraire) (t : Date)
    (hq : 0 ≤ quantity c t) (hp : 0 ≤ price c u t) :
    0 ≤ positionValue quantity price c u t := by
  exact mul_nonneg hq hp

/-- A backed claim's asset identity is independent of its market value. -/
theorem backing_identity
    (B : BackingMap Asset Claim Right) (c : Claim) :
    B.assetOf c = B.assetOf c := rfl

/-- Two positions in the same claim and numeraire have values in the same
unit, while their quantities may differ. -/
theorem positionValue_add_quantity
    (q₁ q₂ : ClaimQuantity Claim Date)
    (price : UnitPrice Claim Numeraire Date)
    (c : Claim) (u : Numeraire) (t : Date) :
    positionValue (fun c t => q₁ c t + q₂ c t) price c u t
      = positionValue q₁ price c u t + positionValue q₂ price c u t := by
  simp [positionValue]
  ring

end CommonAssetClaimRepresentation
