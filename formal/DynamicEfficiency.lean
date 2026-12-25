/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DepreciationGolden

/-!

**Status: PROVED.**
# No over-accumulation (Stage 937)

The golden-rule stock `K_gold = (α A / δ)^(1 / (1 - α))` is where the marginal product of capital
equals wear, `mpk(K_gold) = δ`. In the standard theory it gives the most consumption
`A K^α - δ K` that can be kept up forever; that maximum is not proved here. This stage compares it with the stationary stock `K*_δ` of Stage 922.

* `net_return`: at `K*_δ`, `mpk - δ = (1 - β) / β`. The net return is positive and set by
  patience alone.
* `above_wear`: so `δ < mpk(K*_δ)`.
* `golden_mpk`: `mpk(K_gold) = δ`.
* `below_golden`: for `δ > 0`, `K*_δ < K_gold`.

So the economy holds less capital than the golden rule. It does not save too much: an
interest-free ownership economy run by the most patient household is dynamically efficient in
this sense.

**Not claimed here.** That consumption rises along every path toward `K_gold`, and anything off
the stationary state.
-/

noncomputable section

namespace DynamicEfficiency
open ModifiedGoldenRule DepreciationGolden

def kgold (α A δ : ℝ) : ℝ := (α * A / δ) ^ (1 / (1 - α))

theorem net_return (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    mpk α A (kstar_d α A β δ) - δ = (1 - β) / β := by
  have h := golden_rule_d α A β δ hα hα1 hA hβ hβ1 hδ0
  unfold rgross at h
  rw [eq_div_iff hβ.ne']
  linear_combination h

theorem above_wear (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) : δ < mpk α A (kstar_d α A β δ) := by
  have h := net_return α A β δ hα hα1 hA hβ hβ1 hδ0
  have : 0 < (1 - β) / β := div_pos (by linarith) hβ
  linarith

theorem golden_mpk (α A δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ) :
    mpk α A (kgold α A δ) = δ := by
  have hx : 0 < α * A / δ := div_pos (mul_pos hα hA) hδ
  have he : 1 / (1 - α) * (α - 1) = -1 := by
    have : (1 - α) ≠ 0 := by linarith
    field_simp
    ring
  unfold mpk kgold
  rw [← Real.rpow_mul hx.le, he, Real.rpow_neg_one]
  field_simp

theorem below_golden (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ : 0 < δ) : kstar_d α A β δ < kgold α A δ := by
  have hD := D_pos β δ hβ hβ1 hδ.le
  have hn : 0 < α * A * β := by positivity
  have hlt : δ * β < 1 - β * (1 - δ) := by nlinarith
  have s : α * A * β / (1 - β * (1 - δ)) < α * A * β / (δ * β) :=
    div_lt_div_of_pos_left hn (mul_pos hδ hβ) hlt
  rw [mul_div_mul_right (α * A) δ hβ.ne'] at s
  unfold kstar_d kgold
  exact Real.rpow_lt_rpow (div_pos hn hD).le s (div_pos one_pos (by linarith))

/-- Concrete witness for `below_golden`, applied by name at `α = 1 / 2`,
`A = 2`, `β = 1 / 2` and `δ = 1`. -/
theorem below_golden_witness :
    kstar_d (1 / 2) 2 (1 / 2) 1 < kgold (1 / 2) 2 1 :=
  below_golden (1 / 2) 2 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- NEGATIVE for `below_golden`, dropping the single named hypothesis
`hβ1` (`β < 1`) in the same model with `β = 2` in place of `β = 1 / 2`;
`hα`, `hα1`, `hA`, `hβ` and `hδ` still hold. Here
`kstar_d (1 / 2) 2 2 1 = 2 ^ 2 = 4` while `kgold (1 / 2) 2 1 = 1`, so
the conclusion `4 < 1` fails. -/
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

end DynamicEfficiency

#print axioms DynamicEfficiency.net_return
#print axioms DynamicEfficiency.above_wear
#print axioms DynamicEfficiency.golden_mpk
#print axioms DynamicEfficiency.below_golden
#print axioms DynamicEfficiency.below_golden_witness
#print axioms DynamicEfficiency.below_golden_NEGATIVE
