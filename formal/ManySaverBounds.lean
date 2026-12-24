/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverReduce

/-!
# Many savers: a ceiling on any share and bounds on the saving mass (Stage 973)

**Status: PROVED.**

Setting of Stage 967, with a stationary split `s` on the simplex and saving mass
`M = ∑ κ_j s_j`.

* `ceiling`: every share is at most `(1 + λγ + (1-λ)γ/n) / (1 + γ)`. This does not depend on the
  saving fractions: however frugal one household is, the equal part of issuance caps its share
  strictly below `1` when `n ≥ 2` and `λ < 1`.
* `ceiling_lt_one`: that cap is below `1` when `n ≥ 2`.
* `mass_le`, `le_mass`: the saving mass lies between the smallest and largest saving fraction.

**Not claimed here.** That the ceiling is reached.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ManySaverBounds
open VotedOwnership ConstrainedShares ManySaverReduce

variable {I : Type*} [Fintype I]

theorem ceiling [Nonempty I] (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hfix : stepK γ lam κ s = s) (i : I) :
    s i ≤ (1 + lam * γ + (1 - lam) * γ / (Fintype.card I : ℝ)) / (1 + γ) := by
  have hM := mass_pos κ s hκ hs
  have ha : 0 ≤ 1 + lam * γ := by have := mul_nonneg hl0 hγ.le; linarith
  obtain ⟨hd, e⟩ := fixed_form γ lam κ s hγ hl1 hκ hs hfix i
  have hmul : s i * den γ lam κ (∑ j, κ j * s j) i = cc I γ lam := by
    rw [e]; unfold share; exact div_mul_cancel₀ _ hd.ne'
  have hone : κ i * s i ≤ ∑ j, κ j * s j :=
    single_le_sum (f := fun j => κ j * s j) (fun j _ => mul_nonneg (hκ j).le (hs.1 j))
      (mem_univ i)
  have hq : (1 + lam * γ) * (κ i * s i) / (∑ j, κ j * s j) ≤ 1 + lam * γ := by
    rw [div_le_iff₀ hM]; exact mul_le_mul_of_nonneg_left hone ha
  have hexp : s i * den γ lam κ (∑ j, κ j * s j) i =
      (1 + γ) * s i - (1 + lam * γ) * (κ i * s i) / (∑ j, κ j * s j) := by
    unfold den; ring
  rw [le_div_iff₀ (by linarith)]
  unfold cc at hmul
  linarith

theorem ceiling_lt_one (γ lam : ℝ) (hγ : 0 < γ) (hl1 : lam < 1)
    (h2 : (2 : ℝ) ≤ Fintype.card I) :
    (1 + lam * γ + (1 - lam) * γ / (Fintype.card I : ℝ)) / (1 + γ) < 1 := by
  have hn : (0 : ℝ) < Fintype.card I := by linarith
  have hp : 0 < (1 - lam) * γ := mul_pos (by linarith) hγ
  have h : (1 - lam) * γ / (Fintype.card I : ℝ) < (1 - lam) * γ := by
    rw [div_lt_iff₀ hn]; nlinarith
  rw [div_lt_one (by linarith)]
  nlinarith

theorem mass_le (κ s : I → ℝ) (hs : Simplex s) (K : ℝ) (hK : ∀ i, κ i ≤ K) :
    ∑ j, κ j * s j ≤ K := by
  calc ∑ j, κ j * s j ≤ ∑ j, K * s j :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hK j) (hs.1 j))
    _ = K := by rw [← mul_sum, hs.2, mul_one]

theorem le_mass (κ s : I → ℝ) (hs : Simplex s) (K : ℝ) (hK : ∀ i, K ≤ κ i) :
    K ≤ ∑ j, κ j * s j := by
  calc K = ∑ j, K * s j := by rw [← mul_sum, hs.2, mul_one]
    _ ≤ ∑ j, κ j * s j :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hK j) (hs.1 j))

/-- Concrete witness. Two savers with saving fractions `5 / 8` and `1 / 4`,
issuance growth `γ = 1` and equal-sharing weight `λ = 0`: at the stationary
split `![2 / 3, 1 / 3]` household `0`'s share is at most the ceiling
`(1 + 0 * 1 + (1 - 0) * 1 / 2) / (1 + 1) = 3 / 4`, by `ceiling`. -/
theorem ceiling_witness :
    ![2 / 3, 1 / 3] (0 : Fin 2) ≤
      (1 + 0 * 1 + (1 - 0) * 1 / (Fintype.card (Fin 2) : ℝ)) / (1 + 1) := by
  have hκ : ∀ i : Fin 2, (0 : ℝ) < ![(5 : ℝ) / 8, 1 / 4] i := fun i => by
    fin_cases i <;> norm_num
  have hs : Simplex ![2 / 3, 1 / 3] :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hfix : stepK 1 0 ![5 / 8, 1 / 4] ![2 / 3, 1 / 3] = ![2 / 3, 1 / 3] := by
    funext i
    fin_cases i <;> norm_num [stepK, saveStep, VotedOwnership.issue, Fin.sum_univ_two]
  exact ceiling 1 0 ![(5 : ℝ) / 8, 1 / 4] ![(2 : ℝ) / 3, 1 / 3] (by norm_num) (by norm_num)
    (by norm_num) hκ hs hfix 0

/-- NEGATIVE. Drop the named hypothesis `hs` (`Simplex s`). At the same
saving fractions, issuance growth and equal-sharing weight, the split
`![-1 / 4, 5 / 4]` is stationary but not on the simplex, and household
`1` holds `5 / 4`, above the ceiling `3 / 4`, so the `ceiling` conclusion
fails. -/
theorem ceiling_NEGATIVE :
    ¬ ∀ s : Fin 2 → ℝ, stepK 1 0 ![5 / 8, 1 / 4] s = s →
      ∀ i : Fin 2, s i ≤
        (1 + 0 * 1 + (1 - 0) * 1 / (Fintype.card (Fin 2) : ℝ)) / (1 + 1) := by
  intro h
  have hfix : stepK 1 0 ![5 / 8, 1 / 4] ![-1 / 4, 5 / 4] = ![-1 / 4, 5 / 4] := by
    funext i
    fin_cases i <;> norm_num [stepK, saveStep, VotedOwnership.issue, Fin.sum_univ_two]
  have hle := h ![-1 / 4, 5 / 4] hfix 1
  simp only [Matrix.cons_val_one] at hle
  norm_num at hle

end ManySaverBounds

#print axioms ManySaverBounds.ceiling
#print axioms ManySaverBounds.ceiling_lt_one
#print axioms ManySaverBounds.mass_le
#print axioms ManySaverBounds.le_mass
#print axioms ManySaverBounds.ceiling_witness
#print axioms ManySaverBounds.ceiling_NEGATIVE
