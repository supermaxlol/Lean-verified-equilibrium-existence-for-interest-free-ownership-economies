/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# The return on capital from production (Stage 916)

**Status: PROVED.**

Stages 907-914 took the gross return `R` as given. Here `R` comes from production. Output is
`A K^α` with `0 < α < 1`, and the gross return is one plus the marginal product,
`R(K) = 1 + α A K^(α - 1)` (no depreciation).

* `mpk_pos`: the marginal product is positive.
* `golden_rule`: at `K* = (α A β / (1 - β))^(1 / (1 - α))` the patient holder's condition
  `β R(K*) = 1` holds.
* `golden_unique`: `K*` is the only positive capital stock with `β R(K) = 1`.

So the stationary capital stock held by the most patient household is pinned down by its
patience and the technology. It is not a free parameter.

**Not claimed here.** Depreciation, and how wages from production feed the grants.
-/

noncomputable section

namespace ModifiedGoldenRule

def mpk (α A K : ℝ) : ℝ := α * A * K ^ (α - 1)

def kstar (α A β : ℝ) : ℝ := (α * A * β / (1 - β)) ^ (1 / (1 - α))

theorem kstar_pos (α A β : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hβ1 : β < 1) :
    0 < kstar α A β := by
  have : 0 < α * A * β / (1 - β) := div_pos (by positivity) (by linarith)
  unfold kstar
  exact Real.rpow_pos_of_pos this _

theorem mpk_pos (α A K : ℝ) (hα : 0 < α) (hA : 0 < A) (hK : 0 < K) : 0 < mpk α A K := by
  unfold mpk
  exact mul_pos (mul_pos hα hA) (Real.rpow_pos_of_pos hK _)

/-- **At `K*` the patient holder's Euler condition holds.** -/
theorem golden_rule (α A β : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) : β * (1 + mpk α A (kstar α A β)) = 1 := by
  have hx : 0 < α * A * β / (1 - β) := div_pos (by positivity) (by linarith)
  have he : 1 / (1 - α) * (α - 1) = -1 := by
    have : (1 : ℝ) - α ≠ 0 := by linarith
    field_simp
    ring
  have hp : kstar α A β ^ (α - 1) = (α * A * β / (1 - β))⁻¹ := by
    unfold kstar
    rw [← Real.rpow_mul hx.le, he, Real.rpow_neg_one]
  unfold mpk
  rw [hp, inv_div]
  have h1 : (1 : ℝ) - β ≠ 0 := by linarith
  field_simp
  ring

/-- **`K*` is the only positive capital stock where the patient holder is content.** -/
theorem golden_unique (α A β K : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hK : 0 < K) (h : β * (1 + mpk α A K) = 1) : K = kstar α A β := by
  have hx : 0 < α * A * β / (1 - β) := div_pos (by positivity) (by linarith)
  have hne : α * A * β ≠ 0 := by positivity
  have hp : K ^ (α - 1) = (α * A * β / (1 - β))⁻¹ := by
    rw [inv_div, eq_div_iff hne]
    unfold mpk at h
    linear_combination h
  have hα0 : α - 1 ≠ 0 := by linarith
  have hK1 : K = (K ^ (α - 1)) ^ (1 / (α - 1)) := by
    rw [← Real.rpow_mul hK.le, mul_one_div_cancel hα0, Real.rpow_one]
  have e : (1 : ℝ) / (1 - α) = -(1 / (α - 1)) := by
    rw [← div_neg, neg_sub]
  rw [hK1, hp, Real.inv_rpow hx.le]
  unfold kstar
  rw [e, Real.rpow_neg hx.le]

/-- Concrete witness for `golden_rule`, applied by name at `α = 1 / 2`,
`A = 2` and `β = 1 / 2`: here `kstar (1 / 2) 2 (1 / 2) = 1`, the
marginal product there is `1`, and `β * (1 + mpk) = 1`. -/
theorem golden_rule_witness :
    (1 / 2 : ℝ) * (1 + mpk (1 / 2) 2 (kstar (1 / 2) 2 (1 / 2))) = 1 :=
  golden_rule (1 / 2) 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- NEGATIVE for `golden_rule`, dropping the single named hypothesis
`hA` (`0 < A`) in the same model with `A = 0` in place of `A = 2`;
`hα`, `hα1`, `hβ` and `hβ1` still hold. With no production the
marginal product is `0`, the gross return is `1`, and
`β * (1 + mpk) = 1 / 2 ≠ 1`. -/
theorem golden_rule_NEGATIVE :
    ¬ (1 / 2 : ℝ) * (1 + mpk (1 / 2) 0 (kstar (1 / 2) 0 (1 / 2))) = 1 := by
  have hk : kstar (1 / 2 : ℝ) 0 (1 / 2) = 0 := by
    unfold kstar
    rw [show ((1 / 2 : ℝ) * 0 * (1 / 2) / (1 - 1 / 2)) = 0 by norm_num]
    exact Real.zero_rpow (by norm_num)
  have hm : mpk (1 / 2 : ℝ) 0 (kstar (1 / 2) 0 (1 / 2)) = 0 := by
    rw [hk]
    unfold mpk
    norm_num
  rw [hm]
  norm_num

end ModifiedGoldenRule

#print axioms ModifiedGoldenRule.kstar_pos
#print axioms ModifiedGoldenRule.mpk_pos
#print axioms ModifiedGoldenRule.golden_rule
#print axioms ModifiedGoldenRule.golden_unique
#print axioms ModifiedGoldenRule.golden_rule_witness
#print axioms ModifiedGoldenRule.golden_rule_NEGATIVE
