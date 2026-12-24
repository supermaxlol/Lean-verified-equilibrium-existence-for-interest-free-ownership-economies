/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverOrder

/-!
# Many savers: equal saving gives equal shares, unequal saving does not (Stage 971)

**Status: PROVED.**

Setting of Stages 967 and 970, with a stationary split `s` on the simplex.

* `uniform`: if every household saves the same fraction, every share is `1/n`.
* `exists_above`: if two households save different fractions, some household holds strictly
  more than `1/n`.
* `exists_below`: and some household holds strictly less than `1/n`.

So under these rules ownership stays unequal exactly when saving behaviour differs. The equal
part of new issuance keeps every share above the floor of Stage 970, but does not erase the gap.

**Not claimed here.** How large the gap is as a function of the `κ_i`.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ManySaverUnequal
open VotedOwnership ConstrainedShares ManySaverReduce ManySaverOrder

variable {I : Type*} [Fintype I] [Nonempty I]

theorem uniform (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hfix : stepK γ lam κ s = s)
    (hκc : ∀ i j, κ i = κ j) (i : I) : s i = 1 / (Fintype.card I : ℝ) := by
  have hn := card_pos_real (I := I)
  have h : ∑ j, s j = ∑ _j : I, s i :=
    sum_congr rfl (fun j _ => equal_save γ lam κ s hγ hl0 hl1 hκ hs hfix j i (hκc j i))
  rw [hs.2, sum_const, card_univ, nsmul_eq_mul] at h
  rw [eq_div_iff hn.ne']
  linarith

theorem exists_above (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hfix : stepK γ lam κ s = s) (i j : I)
    (hij : κ i < κ j) : ∃ k, 1 / (Fintype.card I : ℝ) < s k := by
  have hn := card_pos_real (I := I)
  by_contra hne
  have hall : ∀ k, s k ≤ 1 / (Fintype.card I : ℝ) := fun k => not_lt.1 (fun h => hne ⟨k, h⟩)
  have hlt := order γ lam κ s hγ hl0 hl1 hκ hs hfix i j hij
  have hsum : ∑ k, s k < ∑ _k : I, 1 / (Fintype.card I : ℝ) :=
    sum_lt_sum (fun k _ => hall k) ⟨i, mem_univ i, lt_of_lt_of_le hlt (hall j)⟩
  rw [hs.2, sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hn.ne'] at hsum
  exact lt_irrefl _ hsum

theorem exists_below (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hfix : stepK γ lam κ s = s) (i j : I)
    (hij : κ i < κ j) : ∃ k, s k < 1 / (Fintype.card I : ℝ) := by
  have hn := card_pos_real (I := I)
  by_contra hne
  have hall : ∀ k, 1 / (Fintype.card I : ℝ) ≤ s k := fun k => not_lt.1 (fun h => hne ⟨k, h⟩)
  have hlt := order γ lam κ s hγ hl0 hl1 hκ hs hfix i j hij
  have hsum : ∑ _k : I, 1 / (Fintype.card I : ℝ) < ∑ k, s k :=
    sum_lt_sum (fun k _ => hall k) ⟨j, mem_univ j, lt_of_le_of_lt (hall i) hlt⟩
  rw [hs.2, sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hn.ne'] at hsum
  exact lt_irrefl _ hsum

/-- Concrete witness. Two savers with saving fractions `5 / 8` and `1 / 4`,
issuance growth `γ = 1` and equal-sharing weight `λ = 0`: at the stationary
split `![2 / 3, 1 / 3]` some household holds strictly more than `1 / 2`, by
`exists_above`. -/
theorem exists_above_witness :
    ∃ k : Fin 2, 1 / (Fintype.card (Fin 2) : ℝ) < ![2 / 3, 1 / 3] k := by
  have hκ : ∀ i : Fin 2, (0 : ℝ) < (![5 / 8, 1 / 4] : Fin 2 → ℝ) i := fun i => by
    fin_cases i <;> norm_num
  have hs : Simplex (![2 / 3, 1 / 3] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hfix : stepK (1 : ℝ) (0 : ℝ) (![5 / 8, 1 / 4] : Fin 2 → ℝ)
      (![2 / 3, 1 / 3] : Fin 2 → ℝ) = (![2 / 3, 1 / 3] : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [stepK, saveStep, VotedOwnership.issue, Fin.sum_univ_two]
  have hij : (![5 / 8, 1 / 4] : Fin 2 → ℝ) (1 : Fin 2) <
      (![5 / 8, 1 / 4] : Fin 2 → ℝ) (0 : Fin 2) := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  exact exists_above (1 : ℝ) (0 : ℝ) (![5 / 8, 1 / 4] : Fin 2 → ℝ)
    (![2 / 3, 1 / 3] : Fin 2 → ℝ) (by norm_num) (by norm_num) (by norm_num) hκ hs hfix
    (1 : Fin 2) (0 : Fin 2) hij

/-- NEGATIVE. Drop the named hypothesis `hij` (`κ i < κ j` for some pair):
with equal saving fractions `![1 / 2, 1 / 2]` at the same issuance growth
and equal-sharing weight, the stationary split `![1 / 2, 1 / 2]` on the
simplex has no household holding strictly more than `1 / 2`, so the
`exists_above` conclusion fails. -/
theorem exists_above_NEGATIVE :
    ¬ ∀ s : Fin 2 → ℝ, Simplex s → stepK 1 0 ![1 / 2, 1 / 2] s = s →
      ∃ k : Fin 2, 1 / (Fintype.card (Fin 2) : ℝ) < s k := by
  intro h
  have hs : Simplex (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hfix : stepK (1 : ℝ) (0 : ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ)
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) = (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [stepK, saveStep, VotedOwnership.issue, Fin.sum_univ_two]
  obtain ⟨k, hk⟩ := h ![1 / 2, 1 / 2] hs hfix
  fin_cases k <;> norm_num at hk

end ManySaverUnequal

#print axioms ManySaverUnequal.uniform
#print axioms ManySaverUnequal.exists_above
#print axioms ManySaverUnequal.exists_below
#print axioms ManySaverUnequal.exists_above_witness
#print axioms ManySaverUnequal.exists_above_NEGATIVE
