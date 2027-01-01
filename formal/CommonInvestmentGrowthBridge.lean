import InvestmentGrowth
import CommonEconomicOntology
import Mathlib

/-!
# Investment-growth to common ontology bridge

The existing InvestmentGrowth model scales productive capacities by the
aggregate savings coordinate. This module exposes that existing scale
transformation as the asset-stock coordinate of the common ontology.
It does not identify savings value with physical units: the conversion
factor is represented explicitly by a capacity-per-value coefficient.
-/

noncomputable section

namespace CommonInvestmentGrowthBridge

open InvestmentGrowth

variable {Sx J Hh : Type*}
variable [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Capacity per unit of the investment model's scale coordinate.
This is the explicit conversion from the model's scale numeraire to
physical productive-asset units. -/
def capacityCoefficient (E : Economy Sx J Hh) : J → ℝ := E.K

/-- Physical productive capacity represented in the ontology after the
existing InvestmentGrowth scale transformation. -/
def assetView (E : Economy Sx J Hh) (g : ℝ) (hg : 0 < g) :
    CommonEconomicOntology.AssetStocks J Unit where
  quantity := fun j _ => g * capacityCoefficient E j

/-- The ontology asset coordinate is exactly the capacity coordinate of
the existing scaled economy. -/
theorem assetView_recovers_scaled_capacity
    (E : Economy Sx J Hh) (g : ℝ) (hg : 0 < g) :
    (assetView E g hg).quantity = fun j _ => (scale E g hg).K j := by
  rfl

/-- Equilibrium is preserved by the existing scale theorem, and the
ontology view records the corresponding scaled productive capacity. -/
theorem scaled_equilibrium_with_asset_view
    (E : Economy Sx J Hh) (g : ℝ) (hg : 0 < g)
    {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm E S q u) :
    Eqm (scale E g hg) (fun h => g * S h) q
      (fun h j => g * u h j) ∧
    (assetView E g hg).quantity = fun j _ => (scale E g hg).K j :=
  ⟨scale_eqm E hg e, assetView_recovers_scaled_capacity E g hg⟩

/-- In the existing GStep model, the scale coordinate is total household
savings. This theorem exposes that modelling choice without interpreting
a monetary/value quantity as a physical unit. -/
theorem gstep_scale_is_total_savings
    (E : Economy Sx J Hh) {S S' : Hh → ℝ} {s : Sx}
    (h : GStep E S s S') :
    ∃ hA : 0 < ∑ h, S h,
      (scale E (∑ h, S h) hA).K =
        fun j => (∑ h, S h) * E.K j := by
  obtain ⟨hA, _hstep⟩ := h
  exact ⟨hA, rfl⟩

/-- Capacity scales linearly with the aggregate savings coordinate.
The result concerns the existing model's capacity representation; an
economic claim that savings purchase physical capital still requires an
independently justified conversion technology. -/
theorem capacity_homogeneous
    (E : Economy Sx J Hh) (g₁ g₂ : ℝ)
    (h₁ : 0 < g₁) (h₂ : 0 < g₂) :
    (assetView E (g₁ * g₂) (mul_pos h₁ h₂)).quantity =
      fun j _ => g₁ * (assetView E g₂ h₂).quantity j () := by
  funext j
  simp [assetView, capacityCoefficient]
  ring

end CommonInvestmentGrowthBridge

#print axioms CommonInvestmentGrowthBridge.assetView_recovers_scaled_capacity
#print axioms CommonInvestmentGrowthBridge.scaled_equilibrium_with_asset_view
#print axioms CommonInvestmentGrowthBridge.gstep_scale_is_total_savings
#print axioms CommonInvestmentGrowthBridge.capacity_homogeneous
