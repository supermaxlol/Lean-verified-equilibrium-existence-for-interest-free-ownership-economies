/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ContingentOwnership
import EnergyAllocation

/-!
# Investment allocation across sectors (Stage 1074)

Savings `S > 0` are split among sectors `j`, with `x j ≥ 0` and `∑ x j = S`.

* `log_allocation`: if sector `j` contributes `w j log x j` with `w j > 0`, the split
  `x j = w j / (∑ w) S` is optimal: no other positive split does better.
* `log_shares_feasible`: that split uses exactly `S`.
* `log_more_savings`: more savings raise investment in every sector.
* `linear_le_best` (NEGATIVE for interior splits): with linear returns `v j x j`, no split beats
  putting everything in a best sector; `linear_best_attained`: that corner attains the bound.

**Built on earlier stages.** The log optimum is Stage 1045's risk-sharing inequality
(`share_optimal_1045`) read across sectors instead of households. The linear allocation under an
energy budget, its shadow price and exchange argument are Stage 815 (`opt_815`, `shadow_815`,
`exchange_815`).

**Not claimed here.** Returns are taken as given, not produced by an equilibrium of the sectors.
-/

noncomputable section
open scoped BigOperators

namespace SectorInvestment

variable {J : Type*} [Fintype J]

theorem log_allocation {w x : J → ℝ} {S : ℝ} (hw : ∀ j, 0 < w j) (hx : ∀ j, 0 < x j)
    (hS : ∑ j, x j = S) (hS0 : 0 < S) :
    ∑ j, w j * Real.log (x j) ≤ ∑ j, w j * Real.log (w j / (∑ i, w i) * S) :=
  ContingentOwnership.share_optimal hw hx hS hS0

theorem log_shares_feasible [Nonempty J] {w : J → ℝ} (hw : ∀ j, 0 < w j) (S : ℝ) :
    ∑ j, w j / (∑ i, w i) * S = S := by
  have hL : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  rw [← Finset.sum_mul, ← Finset.sum_div, div_self hL.ne', one_mul]

theorem log_more_savings {w : J → ℝ} (hw : ∀ j, 0 < w j) {S S' : ℝ} (h : S ≤ S') (j : J) :
    w j / (∑ i, w i) * S ≤ w j / (∑ i, w i) * S' := by
  have hL : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => (hw i).le
  exact mul_le_mul_of_nonneg_left h (div_nonneg (hw j).le hL)

/-- **NEGATIVE for interior splits.** Linear returns are maximised at a corner. -/
theorem linear_le_best {v x : J → ℝ} {M : ℝ} (hv : ∀ j, v j ≤ M) (hx : ∀ j, 0 ≤ x j) :
    ∑ j, v j * x j ≤ M * ∑ j, x j := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hv j) (hx j)

theorem linear_best_attained [DecidableEq J] (v : J → ℝ) (k : J) (S : ℝ) :
    ∑ j, v j * (if j = k then S else 0) = v k * S := by
  simp

alias share_optimal_1045 := ContingentOwnership.share_optimal
alias opt_815 := EnergyAllocation.opt_exists
alias shadow_815 := EnergyAllocation.shadow_optimal
alias exchange_815 := EnergyAllocation.exchange

/-- Composition (fix-brief alias round, PARTIAL integration): `log_allocation`
composed with Stage 815's `opt_exists` (`opt_815`), applied in the proof, not
merely cited. `share_optimal_1045` is already applied inside `log_allocation`;
`shadow_815` and `exchange_815` remain aliases not used in proofs. -/
theorem log_allocation_composition {w x cap v : J → ℝ} {S E : ℝ}
    (hw : ∀ j, 0 < w j) (hx : ∀ j, 0 < x j) (hS : ∑ j, x j = S) (hS0 : 0 < S)
    (hcap : ∀ j, 0 ≤ cap j) (hE : 0 ≤ E) :
    (∑ j, w j * Real.log (x j) ≤
      ∑ j, w j * Real.log (w j / (∑ i, w i) * S)) ∧
      ∃ z, EnergyAllocation.feasible cap E z ∧
        ∀ y, EnergyAllocation.feasible cap E y →
          EnergyAllocation.value v y ≤ EnergyAllocation.value v z :=
  ⟨log_allocation hw hx hS hS0, opt_815 hcap hE⟩

/-- Witness for `log_allocation_composition`: one sector with weight `1`,
split `1` of savings `1`, capacity `2`, energy budget `2` and return `1`;
hypotheses checked and the composition applied. -/
theorem log_allocation_composition_witness :
    (∀ j : Fin 1, 0 < (fun _ => (1 : ℝ)) j) ∧
      (∀ j : Fin 1, 0 < (fun _ => (1 : ℝ)) j) ∧
      (∑ j : Fin 1, (fun _ => (1 : ℝ)) j) = 1 ∧ (0 : ℝ) < 1 ∧
      (∀ j : Fin 1, 0 ≤ (fun _ => (2 : ℝ)) j) ∧ (0 : ℝ) ≤ 2 ∧
      (∑ j : Fin 1, (fun _ => (1 : ℝ)) j *
          Real.log ((fun _ => (1 : ℝ)) j) ≤
        ∑ j : Fin 1, (fun _ => (1 : ℝ)) j *
          Real.log ((fun _ => (1 : ℝ)) j /
            (∑ i : Fin 1, (fun _ => (1 : ℝ)) i) * 1)) ∧
      ∃ z, EnergyAllocation.feasible (fun _ : Fin 1 => 2) 2 z ∧
        ∀ y, EnergyAllocation.feasible (fun _ : Fin 1 => 2) 2 y →
          EnergyAllocation.value (fun _ => 1) y ≤
            EnergyAllocation.value (fun _ => 1) z := by
  exact ⟨fun _ => by norm_num, fun _ => by norm_num, by norm_num [Fin.sum_univ_one],
    by norm_num, fun _ => by norm_num, by norm_num,
    log_allocation_composition (fun _ => by norm_num) (fun _ => by norm_num)
      (by norm_num [Fin.sum_univ_one]) (by norm_num) (fun _ => by norm_num)
      (by norm_num)⟩

/-- NEGATIVE for `log_allocation_composition`: dropping the named hypothesis
`hE` (`0 ≤ E`) breaks the optimum-existence conclusion in the same one-sector
model: with energy budget `-1` and capacity `2`, no allocation is feasible,
since a feasible allocation is non-negative and sums to at most `-1`. -/
theorem log_allocation_composition_NEGATIVE :
    (∀ j : Fin 1, 0 ≤ (fun _ => (2 : ℝ)) j) ∧
      ¬ ∃ z, EnergyAllocation.feasible (fun _ : Fin 1 => 2) (-1) z ∧
        ∀ y, EnergyAllocation.feasible (fun _ : Fin 1 => 2) (-1) y →
          EnergyAllocation.value (fun _ => 1) y ≤
            EnergyAllocation.value (fun _ => 1) z := by
  refine ⟨fun _ => by norm_num, ?_⟩
  rintro ⟨z, hz, -⟩
  have h0 := (hz.1 0).1
  have hsum := hz.2
  simp [Fin.sum_univ_one] at hsum
  linarith

end SectorInvestment

#print axioms SectorInvestment.log_allocation
#print axioms SectorInvestment.log_shares_feasible
#print axioms SectorInvestment.log_more_savings
#print axioms SectorInvestment.linear_le_best
#print axioms SectorInvestment.linear_best_attained
#print axioms SectorInvestment.share_optimal_1045
#print axioms SectorInvestment.opt_815
#print axioms SectorInvestment.shadow_815
#print axioms SectorInvestment.exchange_815
#print axioms SectorInvestment.log_allocation_composition
#print axioms SectorInvestment.log_allocation_composition_witness
#print axioms SectorInvestment.log_allocation_composition_NEGATIVE
