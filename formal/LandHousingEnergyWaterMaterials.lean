/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IntermediateBottlenecks

/-!
# Land, housing, energy, water and materials as named fixed stocks

Reconciliation against main `49bf9c62`: energy allocation, material
reproduction, natural-capital and common-stock dynamics are already on
main (`EnergyAllocation`, `SelfReproduction`,
`NaturalCapitalAndClimateTransition`, `ExternalitiesAndCommonResources`).
Land appears there as a factor name and as pledgeable collateral value,
housing only as a named not-yet-joined item, and water only in the
finance sense of a payment waterfall. No landed module puts land,
housing, energy, water and materials in one statement as five named
stocks that can each bind.

This module is only that missing join, at fixed proportions. The five
stocks are supplied; output is the existing fixed-proportion output
`IntermediateBottlenecks.out`. Exact reuse, applied in proofs:
`IntermediateBottlenecks.out_le`, `out_attained` and `slack_useless`.

**Status: PARTIAL.** Fixed proportions and supplied stocks. No rent,
owner, price, substitution, stock dynamics or join to the vote core is
claimed; those remain OPEN. A named stock here is a quantity, not a
legal title to land or housing and not a water right.
-/

namespace LandHousingEnergyWaterMaterials

noncomputable section

/-- The five named stocks, in order: land, housing, energy, water,
materials. -/
def stockName : Fin 5 → String
  | 0 => "land"
  | 1 => "housing"
  | 2 => "energy"
  | 3 => "water"
  | 4 => "materials"

/-- Output feasible from the five stocks at fixed requirements `a`:
the existing fixed-proportion output, not a new production function. -/
def output (a x : Fin 5 → ℝ) : ℝ :=
  IntermediateBottlenecks.out a x

/-- Every named stock caps output: land, housing, energy, water and
materials each bound output by stock over requirement. -/
theorem output_le_each (a x : Fin 5 → ℝ) (i : Fin 5) :
    output a x ≤ x i / a i :=
  IntermediateBottlenecks.out_le a x i

/-- Some named stock binds: output is attained at one of the five. -/
theorem binding_stock_exists (a x : Fin 5 → ℝ) :
    ∃ i : Fin 5, output a x = x i / a i :=
  IntermediateBottlenecks.out_attained a x

/-- Raising a slack named stock alone leaves output unchanged. -/
theorem slack_stock_raise_useless {a x : Fin 5 → ℝ}
    (ha : ∀ i, 0 < a i) {k : Fin 5} {v : ℝ}
    (hslack : output a x < x k / a k) (hv : x k ≤ v) :
    output a (Function.update x k v) = output a x :=
  IntermediateBottlenecks.slack_useless ha hslack hv

/-- A target output is feasible exactly when every named stock meets
its floor: requirement times target does not exceed the stock, for
land, housing, energy, water and materials alike. -/
theorem feasible_iff_floors {a x : Fin 5 → ℝ} (ha : ∀ i, 0 < a i)
    (y : ℝ) :
    y ≤ output a x ↔ ∀ i : Fin 5, a i * y ≤ x i := by
  constructor
  · intro hy i
    have h := le_trans hy (output_le_each a x i)
    rw [le_div_iff₀ (ha i)] at h
    linarith [h]
  · intro h
    unfold output IntermediateBottlenecks.out
    apply Finset.le_inf'
    intro i _
    rw [le_div_iff₀ (ha i)]
    linarith [h i]

/-- Witness: unit requirements and ten units of each named stock meet
target ten, every floor holds with equality, and a binding stock
exists. -/
theorem witness_ten_each :
    (10 : ℝ) ≤ output (fun _ => 1) (fun _ => 10) ∧
      (∀ i : Fin 5, (fun _ => (1 : ℝ)) i * 10 ≤ (fun _ => (10 : ℝ)) i) ∧
      ∃ i : Fin 5, output (fun _ => 1) (fun _ => 10) =
        (fun _ => (10 : ℝ)) i / (fun _ => (1 : ℝ)) i := by
  have ha : ∀ i : Fin 5, 0 < (fun _ => (1 : ℝ)) i := fun _ => one_pos
  refine ⟨(feasible_iff_floors ha 10).2 (fun _ => by norm_num),
    fun _ => by norm_num, binding_stock_exists _ _⟩

/-- NEGATIVE, dropping the housing floor: land, energy, water and
materials each hold ten and housing holds two, at unit requirements.
Target three meets the other four floors and still is not feasible;
abundance in the other named stocks does not substitute for housing. -/
theorem housing_short_NEGATIVE :
    (∀ i : Fin 5, i ≠ 1 →
      (fun _ => (1 : ℝ)) i * 3 ≤ ![10, 2, 10, 10, 10] i) ∧
      ¬ (3 : ℝ) ≤ output (fun _ => 1) ![10, 2, 10, 10, 10] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all <;> norm_num
  · intro h
    have h1 := le_trans h (output_le_each (fun _ => 1)
      ![10, 2, 10, 10, 10] 1)
    norm_num at h1

end

end LandHousingEnergyWaterMaterials

#print axioms LandHousingEnergyWaterMaterials.feasible_iff_floors
#print axioms LandHousingEnergyWaterMaterials.witness_ten_each
#print axioms LandHousingEnergyWaterMaterials.housing_short_NEGATIVE
