/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import TiedBottleneckRentAllocation

/-!
# Rent on the five named stocks: only the binding stock earns

Reconciliation against main `49bf9c62`: the five named stocks -- land,
housing, energy, water, materials -- are stated in one place on the
branch `closure-next47-land-stocks` (`LandHousingEnergyWaterMaterials`,
draft-check success), with rent, owner, price and any join to the vote
core named OPEN there. Bottleneck rent is already on main: Stage 1135
(`GridCapacityInvestment.unique_bottleneck`, `slack_free`,
`exists_equilibrium`) and Stage 1160
(`TiedBottleneckRentAllocation.tied_equilibria_characterised`,
`tied_rent_total_pinned`, `tied_split_not_pinned`). No landed module
reads the five named stocks as the capacities in that rent model.

This module is only that join, at unit requirements: each unit of
output needs one unit of each named stock, so a stock's capacity
`X k` is directly the output it can support, and `w k` is the rent
per unit of stock `k`. Exact reuse, applied in proofs:
`GridCapacityInvestment.unique_bottleneck`, `slack_free` and
`exists_equilibrium`; `TiedBottleneckRentAllocation`
`tied_equilibria_characterised`, `tied_rent_total_pinned` and
`tied_split_not_pinned`. No rent result is reproved here.

**Status: PARTIAL.** Unit requirements, supplied capacities and
spending, short run. Who owns a binding stock, how rent is divided
among tied owners (shown below not to be pinned by clearing), any
substitution between stocks, stock dynamics, and the join to the vote
core remain OPEN. A rent here is a price times a supplied capacity,
not a legal title and not a claim that any named owner receives it.
-/

namespace LandStockRent

open GridCapacityInvestment TiedBottleneckRentAllocation

/-- The five named stocks, in order: land, housing, energy, water,
materials. Index `0` is land and index `1` is housing below. -/
def stockName : Fin 5 → String
  | 0 => "land"
  | 1 => "housing"
  | 2 => "energy"
  | 3 => "water"
  | 4 => "materials"

/-- Land as the strict bottleneck takes all the rent: if land's
capacity is strictly below housing, energy, water and materials,
output is land's capacity, every other named stock earns nothing,
land's rent per unit is the whole output price, and total land rent
is all of spending. -/
theorem land_strict_bottleneck_takes_rent {X : Fin 5 → ℝ} {M p Q : ℝ}
    {w : Fin 5 → ℝ} (hM : 0 < M) (E : ShortRun X M p Q w)
    (hk0 : ∀ j : Fin 5, j ≠ 0 → X 0 < X j) :
    Q = X 0 ∧ (∀ j : Fin 5, j ≠ 0 → w j = 0) ∧ w 0 = p ∧
      p = M / X 0 ∧ w 0 * X 0 = M :=
  GridCapacityInvestment.unique_bottleneck hM E hk0

/-- A named stock with slack earns nothing: if output is below the
capacity of stock `k` -- land, housing, energy, water or materials --
its rent per unit and its total rent are both zero. Abundance in a
stock is exactly what destroys its rent. -/
theorem slack_stock_earns_nothing {X : Fin 5 → ℝ} {M p Q : ℝ}
    {w : Fin 5 → ℝ} (E : ShortRun X M p Q w) {k : Fin 5}
    (hk : Q < X k) :
    w k = 0 ∧ w k * X k = 0 :=
  GridCapacityInvestment.slack_free E hk

/-- The five-stock rent equilibrium characterised: with smallest
capacity `Q₀ > 0` among the five named stocks and spending `M > 0`,
clearing holds exactly when output is `Q₀`, price is `M / Q₀`, rents
are nonnegative, only stocks at the smallest capacity earn a positive
rent, and rents per unit sum to the price. -/
theorem five_stock_rent_characterised {X : Fin 5 → ℝ} {M p Q Q₀ : ℝ}
    {w : Fin 5 → ℝ} (hM : 0 < M) (hQ : 0 < Q₀)
    (hmin : ∀ k : Fin 5, Q₀ ≤ X k) (hmin' : ∃ k : Fin 5, X k = Q₀) :
    ShortRun X M p Q w ↔
      Q = Q₀ ∧ p = M / Q₀ ∧ (∀ k : Fin 5, 0 ≤ w k) ∧
      (∀ k : Fin 5, X k ≠ Q₀ → w k = 0) ∧ ∑ k, w k = p :=
  TiedBottleneckRentAllocation.tied_equilibria_characterised
    hM hQ hmin hmin'

/-- Total rent over the five named stocks is pinned even when its
division is not: total rent is all of spending `M`, each named
stock's rent lies in `[0, M]`, and rent shares sum to one. -/
theorem five_stock_total_rent_pinned {X : Fin 5 → ℝ} {M p Q Q₀ : ℝ}
    {w : Fin 5 → ℝ} (hM : 0 < M) (hQ : 0 < Q₀)
    (hmin : ∀ k : Fin 5, Q₀ ≤ X k) (hmin' : ∃ k : Fin 5, X k = Q₀)
    (E : ShortRun X M p Q w) :
    ∑ k, w k * X k = M ∧
    (∀ k : Fin 5, 0 ≤ w k * X k ∧ w k * X k ≤ M) ∧
    ∑ k, (w k * X k) / M = 1 :=
  TiedBottleneckRentAllocation.tied_rent_total_pinned
    hM hQ hmin hmin' E

/-- NEGATIVE: tied land and housing do not pin the rent split. If
land and housing are both at the smallest capacity `Q₀`, there are
clearing equilibria with identical price and output giving all rent
to land, all rent to housing, and every convex combination between
them. Clearing determines total rent; which tied owner receives it is
an ownership or governance assignment, not a market result. -/
theorem tied_land_housing_split_not_pinned_NEGATIVE
    {X : Fin 5 → ℝ} {M Q₀ : ℝ} (hM : 0 < M) (hQ : 0 < Q₀)
    (hmin : ∀ k : Fin 5, Q₀ ≤ X k) (hland : X 0 = Q₀)
    (hhousing : X 1 = Q₀) :
    let w₁ : Fin 5 → ℝ := Function.update 0 0 (M / Q₀)
    let w₂ : Fin 5 → ℝ := Function.update 0 1 (M / Q₀)
    ShortRun X M (M / Q₀) Q₀ w₁ ∧ ShortRun X M (M / Q₀) Q₀ w₂ ∧
    w₁ ≠ w₂ ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ShortRun X M (M / Q₀) Q₀ (fun k => t * w₁ k + (1 - t) * w₂ k) :=
  TiedBottleneckRentAllocation.tied_split_not_pinned
    hM hQ hmin hland hhousing (by decide)

/-- Witness: land capacity two, housing, energy, water and materials
capacity ten each, spending twenty. The equilibrium constructed by
Stage 1135 has price ten, output two, land rent per unit ten and
total land rent twenty -- all of spending -- while every other named
stock earns nothing. -/
theorem witness_land_bottleneck_rent :
    ShortRun (fun k : Fin 5 => if k = 0 then (2 : ℝ) else 10)
        20 10 2 (fun k : Fin 5 => if k = 0 then (10 : ℝ) else 0) ∧
      (fun k : Fin 5 => if k = 0 then (10 : ℝ) else 0) 0 * 2 = 20 ∧
      ∀ j : Fin 5, j ≠ 0 →
        (fun k : Fin 5 => if k = 0 then (10 : ℝ) else 0) j = 0 := by
  have hX : ∀ k : Fin 5,
      0 < (fun k : Fin 5 => if k = 0 then (2 : ℝ) else 10) k := by
    intro k
    by_cases hk : k = 0 <;> simp [hk]
  have hk0 : ∀ j : Fin 5, j ≠ 0 →
      (fun k : Fin 5 => if k = 0 then (2 : ℝ) else 10) 0 <
        (fun k : Fin 5 => if k = 0 then (2 : ℝ) else 10) j := by
    intro j hj
    show (if (0 : Fin 5) = 0 then (2 : ℝ) else 10) <
      if j = 0 then (2 : ℝ) else 10
    rw [if_pos rfl, if_neg hj]
    norm_num
  have hE := GridCapacityInvestment.exists_equilibrium
    (ι := Fin 5) (X := fun k : Fin 5 => if k = 0 then (2 : ℝ) else 10)
    (M := 20) (k0 := 0) (by norm_num) hX hk0
  refine ⟨?_, by norm_num, fun j hj => by simp [hj]⟩
  have hp : (20 : ℝ) /
      (fun k : Fin 5 => if k = 0 then (2 : ℝ) else 10) 0 = 10 := by
    show (20 : ℝ) / (if (0 : Fin 5) = 0 then (2 : ℝ) else 10) = 10
    rw [if_pos rfl]
    norm_num
  have hQ : (fun k : Fin 5 => if k = 0 then (2 : ℝ) else 10) 0 = 2 := by
    show (if (0 : Fin 5) = 0 then (2 : ℝ) else 10) = 2
    rw [if_pos rfl]
  rw [hp, hQ] at hE
  exact hE

end LandStockRent

#print axioms LandStockRent.land_strict_bottleneck_takes_rent
#print axioms LandStockRent.five_stock_total_rent_pinned
#print axioms LandStockRent.tied_land_housing_split_not_pinned_NEGATIVE
#print axioms LandStockRent.witness_land_bottleneck_rent
