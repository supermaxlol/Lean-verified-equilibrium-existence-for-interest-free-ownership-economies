/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DepreciationGolden
import TransitionOptimal

/-!
# The patient stock lies below the golden-rule stock (Stage 982)

**Status: PROVED.**

With depreciation `0 < δ`, the golden-rule stock `k_g = (αA/δ)^(1/(1-α))` is where the marginal
product equals depreciation.

* `kgold_pos`, `mpk_kgold`: `k_g > 0` and `α A k_g^(α-1) = δ`.
* `golden_max`: `k_g` maximises stationary consumption `A k^α - δ k` over all `k > 0`.
* `below_golden`: the patient stationary stock `K*_δ` (Stage 937) is strictly below `k_g`.
* `cons_below_golden`: so stationary consumption at `K*_δ` is at most that at `k_g`.

So a patient but discounting holder (`β < 1`) never over-accumulates: it stops short of the stock
that would maximise steady consumption, because waiting has a cost.

**Not claimed here.** Anything about paths away from the stationary state.
-/

noncomputable section

namespace GoldenCompare
open ModifiedGoldenRule DepreciationGolden TransitionOptimal

def kgold (α A δ : ℝ) : ℝ := (α * A / δ) ^ (1 / (1 - α))

theorem kgold_pos (α A δ : ℝ) (hα : 0 < α) (hA : 0 < A) (hδ : 0 < δ) : 0 < kgold α A δ :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hα hA) hδ) _

theorem mpk_kgold (α A δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ) :
    mpk α A (kgold α A δ) = δ := by
  have hx : 0 < α * A / δ := div_pos (mul_pos hα hA) hδ
  have he : 1 / (1 - α) * (α - 1) = -1 := by
    have : (1 : ℝ) - α ≠ 0 := ne_of_gt (by linarith)
    field_simp
    ring
  have hp : kgold α A δ ^ (α - 1) = (α * A / δ)⁻¹ := by
    unfold kgold
    rw [← Real.rpow_mul hx.le, he, Real.rpow_neg_one]
  have hne : α * A ≠ 0 := (mul_pos hα hA).ne'
  unfold mpk
  rw [hp, inv_div, mul_div_assoc', mul_div_cancel_left₀ δ hne]

theorem golden_max (α A δ k : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ)
    (hk : 0 < k) :
    A * k ^ α - δ * k ≤ A * kgold α A δ ^ α - δ * kgold α A δ := by
  have hg := kgold_pos α A δ hα hA hδ
  have h := mul_le_mul_of_nonneg_left
    (rpow_concave k (kgold α A δ) α hk hg hα.le hα1.le) hA.le
  have hm := mpk_kgold α A δ hα hα1 hA hδ
  unfold mpk at hm
  have e : A * (kgold α A δ ^ α + α * kgold α A δ ^ (α - 1) * (k - kgold α A δ)) =
      A * kgold α A δ ^ α + α * A * kgold α A δ ^ (α - 1) * (k - kgold α A δ) := by ring
  rw [e, hm] at h
  have e2 : δ * (k - kgold α A δ) = δ * k - δ * kgold α A δ := by ring
  linarith

theorem below_golden (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ : 0 < δ) : kstar_d α A β δ < kgold α A δ := by
  have hD := D_pos β δ hβ hβ1 hδ.le
  have hnum : 0 < α * A := mul_pos hα hA
  have hb : α * A * β / (1 - β * (1 - δ)) < α * A / δ := by
    rw [div_lt_div_iff₀ hD hδ]
    nlinarith
  have hexp : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
  unfold kstar_d kgold
  exact Real.rpow_lt_rpow (div_pos (mul_pos hnum hβ) hD).le hb hexp

theorem cons_below_golden (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ : 0 < δ) :
    A * kstar_d α A β δ ^ α - δ * kstar_d α A β δ ≤ A * kgold α A δ ^ α - δ * kgold α A δ :=
  golden_max α A δ _ hα hα1 hA hδ (kstar_d_pos α A β δ hα hA hβ hβ1 hδ.le)

/-- Concrete witness for `below_golden`, applied by name at `α = 1 / 2`,
`A = 2`, `β = 1 / 2`, `δ = 1`: the patient stock is below the
golden-rule stock. -/
theorem below_golden_witness :
    kstar_d (1 / 2) 2 (1 / 2) 1 < kgold (1 / 2) 2 1 :=
  below_golden (1 / 2) 2 (1 / 2) 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- NEGATIVE for `below_golden`, dropping the single named hypothesis
`hβ1` (`β < 1`) in the same model with `β = 2` in place of `β = 1 / 2`;
`hα`, `hα1`, `hA`, `hβ` and `hδ` still hold. Here
`kstar_d (1 / 2) 2 2 1 = 4` while `kgold (1 / 2) 2 1 = 1`, so the
patient stock is not below the golden-rule stock. -/
theorem below_golden_NEGATIVE :
    ¬ kstar_d (1 / 2) 2 2 1 < kgold (1 / 2) 2 1 := by
  have hk : kstar_d (1 / 2 : ℝ) 2 2 1 = 4 := by
    unfold kstar_d
    rw [show ((1 / 2 : ℝ) * 2 * 2 / (1 - 2 * (1 - 1))) = 2 by norm_num,
      show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num, Real.rpow_two]
    norm_num
  have hg : kgold (1 / 2 : ℝ) 2 1 = 1 := by
    unfold kgold
    rw [show ((1 / 2 : ℝ) * 2 / 1) = 1 by norm_num, Real.one_rpow]
  rw [hk, hg]
  norm_num

end GoldenCompare

#print axioms GoldenCompare.kgold_pos
#print axioms GoldenCompare.mpk_kgold
#print axioms GoldenCompare.golden_max
#print axioms GoldenCompare.below_golden
#print axioms GoldenCompare.cons_below_golden
#print axioms GoldenCompare.below_golden_witness
#print axioms GoldenCompare.below_golden_NEGATIVE
