/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourChoice
import LabourIncomeEffect

/-!

**Status: PROVED.**
# Labour for every household type (Stage 1003)

Stage 953 solved the interior case `φ m ≤ w` and Stage 954 the corner `w ≤ φ m`. Here both are
put into one closed form. With wage `w > 0`, non-labour income `m ≥ 0` and leisure weight
`φ > 0`, the chosen hours are

  `lopt = max 0 ℓ*`, with `ℓ* = (w - φ m) / ((1 + φ) w)`.

So the household works `ℓ*` when `φ m < w` and does not work when `φ m ≥ w`.

* `lopt_interior`: when `φ m ≤ w`, `lopt = ℓ*`.
* `lopt_corner`: when `w ≤ φ m`, `lopt = 0`.
* `lopt_mem`: `0 ≤ lopt < 1` for every household type.
* `lopt_optimal`: `u(ℓ) ≤ u(lopt)` for every `ℓ ∈ [0, 1)` with `m + w ℓ > 0`.
* `wage_only`: with `m = 0`, `lopt = 1 / (1 + φ)`, whatever the wage.
* `lopt_antitone_income`: more non-labour income never means more hours.
* `works_iff`: the household works a positive amount exactly when `φ m < w`.

The side condition `m + w ℓ > 0` in `lopt_optimal` matters only when `m = 0` and `ℓ = 0`. There
consumption is zero, and Mathlib sets `log 0 = 0`, so the formula `u(0)` is not the true
utility. Every other feasible choice satisfies it.

**Not claimed here.** Uniqueness of the maximiser, and labour supply inside the full economy,
where `w` and `m` depend on the capital stock.
-/

noncomputable section

namespace LabourAllTypes
open LabourChoice LabourIncomeEffect

/-- Optimal hours for any household type: the interior choice, cut off at zero. -/
def lopt (w m φ : ℝ) : ℝ := max 0 (lstar w m φ)

variable {w m φ : ℝ}

theorem lopt_interior (hw : 0 < w) (hm : 0 ≤ m) (hφ : 0 < φ) (hint : φ * m ≤ w) :
    lopt w m φ = lstar w m φ := by
  unfold lopt
  exact max_eq_right (lstar_mem hw hm hφ hint).1

theorem lopt_corner (hw : 0 < w) (hφ : 0 < φ) (hc : w ≤ φ * m) : lopt w m φ = 0 := by
  have hd : 0 < (1 + φ) * w := mul_pos (by linarith) hw
  unfold lopt
  apply max_eq_left
  rw [lstar, div_le_iff₀ hd, zero_mul]
  linarith

theorem lopt_mem (hw : 0 < w) (hm : 0 ≤ m) (hφ : 0 < φ) :
    0 ≤ lopt w m φ ∧ lopt w m φ < 1 := by
  have hd : 0 < (1 + φ) * w := mul_pos (by linarith) hw
  have hL : lstar w m φ < 1 := by
    rw [lstar, div_lt_one hd]
    nlinarith [mul_nonneg hφ.le hm, mul_pos hφ hw]
  unfold lopt
  exact ⟨le_max_left _ _, max_lt zero_lt_one hL⟩

theorem lopt_optimal (hw : 0 < w) (hm : 0 ≤ m) (hφ : 0 < φ) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ)
    (hℓ1 : ℓ < 1) (hpos : 0 < m + w * ℓ) : util w m φ ℓ ≤ util w m φ (lopt w m φ) := by
  rcases le_or_gt (φ * m) w with hint | hint
  · rw [lopt_interior hw hm hφ hint]
    exact LabourChoice.optimal hw hm hφ hint ℓ hℓ1 hpos
  · have hm0 : 0 < m := by
      rcases lt_or_eq_of_le hm with h | h
      · exact h
      · rw [← h, mul_zero] at hint
        linarith
    rw [lopt_corner hw hφ hint.le]
    exact LabourIncomeEffect.corner m hw hm0 hφ hint.le ℓ hℓ0 hℓ1

theorem wage_only (hw : 0 < w) (hφ : 0 < φ) : lopt w 0 φ = 1 / (1 + φ) := by
  have h0 : φ * 0 ≤ w := by
    rw [mul_zero]
    exact hw.le
  rw [lopt_interior hw (le_refl (0 : ℝ)) hφ h0, no_income hw hφ]

theorem lopt_antitone_income (hw : 0 < w) (hφ : 0 < φ) (m₁ m₂ : ℝ) (h : m₁ ≤ m₂) :
    lopt w m₂ φ ≤ lopt w m₁ φ := by
  unfold lopt
  exact max_le (le_max_left _ _) (le_trans (income_effect hw hφ m₁ m₂ h) (le_max_right _ _))

theorem works_iff (hw : 0 < w) (hφ : 0 < φ) : 0 < lopt w m φ ↔ φ * m < w := by
  have hd : 0 < (1 + φ) * w := mul_pos (by linarith) hw
  have key : 0 < lstar w m φ ↔ φ * m < w := by
    rw [lstar, lt_div_iff₀ hd, zero_mul, sub_pos]
  unfold lopt
  constructor
  · intro h
    rcases lt_max_iff.mp h with h0 | h0
    · exact absurd h0 (lt_irrefl 0)
    · exact key.mp h0
  · intro h
    exact lt_max_iff.mpr (Or.inr (key.mpr h))

/-- Concrete witness for `lopt_optimal`, applied by name at wage
`w = 2`, non-labour income `m = 1`, leisure weight `φ = 1` and
comparison hours `ℓ = 0`, so `u(0) ≤ u(lopt)`. -/
theorem lopt_optimal_witness :
    util 2 1 1 0 ≤ util 2 1 1 (lopt 2 1 1) :=
  lopt_optimal (w := (2 : ℝ)) (m := (1 : ℝ)) (φ := (1 : ℝ)) (by norm_num)
    (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num)

/-- NEGATIVE for `lopt_optimal`, dropping the single named hypothesis
`hφ` (a positive leisure weight) in the same model `w = 2`, `m = 1`.
With `φ = -1` instead, `lopt = 0` and `u(0) = 0`, but
`u(1 / 2) = 2 log 2 > 0`, so the `lopt_optimal` conclusion fails
without `hφ`. -/
theorem lopt_optimal_NEGATIVE :
    ¬ ∀ (φ ℓ : ℝ), 0 ≤ ℓ → ℓ < 1 → 0 < 1 + 2 * ℓ →
      util 2 1 φ ℓ ≤ util 2 1 φ (lopt 2 1 φ) := by
  intro h
  have hlopt : lopt 2 1 (-1) = 0 := by
    unfold lopt
    rw [lstar]
    norm_num
  have hu_half : util 2 1 (-1) (1 / 2) = 2 * Real.log 2 := by
    unfold util
    rw [show (1 : ℝ) + 2 * (1 / 2) = 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
    ring
  have hu_zero : util 2 1 (-1) 0 = 0 := by
    unfold util
    rw [show (1 : ℝ) + 2 * 0 = 1 by norm_num,
      show (1 : ℝ) - 0 = 1 by norm_num, Real.log_one]
    norm_num
  have hle := h (-1) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [hlopt, hu_half, hu_zero] at hle
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end LabourAllTypes

#print axioms LabourAllTypes.lopt_interior
#print axioms LabourAllTypes.lopt_corner
#print axioms LabourAllTypes.lopt_mem
#print axioms LabourAllTypes.lopt_optimal
#print axioms LabourAllTypes.wage_only
#print axioms LabourAllTypes.lopt_antitone_income
#print axioms LabourAllTypes.works_iff
#print axioms LabourAllTypes.lopt_optimal_witness
#print axioms LabourAllTypes.lopt_optimal_NEGATIVE
