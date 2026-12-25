/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import CapitalOutput

/-!

**Status: PROVED.**
# The saving rate and the consumption share (Stage 938)

In the stationary state of Stages 922 and 923 the economy invests `δ K` each date to replace wear
and consumes the rest of output.

* `consumption_share`: consumption is the fraction `1 - δ α β / (1 - β (1 - δ))` of output.
* `saving_rate_below_alpha`: the investment rate `δ α β / (1 - β (1 - δ))` is strictly below the
  capital share `α` (for `β < 1`).

So the economy reinvests less than capital earns. The rest of capital income is consumed by the
holder, which is what Stage 928 found.

**Not claimed here.** Saving rates along paths away from the stationary state.
-/

noncomputable section

namespace SavingRate
open ModifiedGoldenRule DepreciationGolden CapitalOutput

theorem consumption_share (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    (A * kstar_d α A β δ ^ α - δ * kstar_d α A β δ) / (A * kstar_d α A β δ ^ α) =
      1 - δ * (α * β / (1 - β * (1 - δ))) := by
  have hK := kstar_d_pos α A β δ hα hA hβ hβ1 hδ0
  have hY : A * kstar_d α A β δ ^ α ≠ 0 := (mul_pos hA (Real.rpow_pos_of_pos hK α)).ne'
  rw [sub_div, div_self hY, mul_div_assoc, capital_output α A β δ hα hα1 hA hβ hβ1 hδ0]

theorem saving_rate_below_alpha (α β δ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 ≤ δ) : δ * (α * β / (1 - β * (1 - δ))) < α := by
  have hD := D_pos β δ hβ hβ1 hδ0
  rw [← mul_div_assoc, div_lt_iff₀ hD]
  nlinarith [mul_pos hα (sub_pos.2 hβ1)]

/-- Concrete witness for `saving_rate_below_alpha`, applied by name at
`α = 1 / 2`, `β = 1 / 2` and `δ = 1`. -/
theorem saving_rate_below_alpha_witness :
    (1 : ℝ) * ((1 / 2) * (1 / 2) / (1 - (1 / 2) * (1 - 1))) < 1 / 2 :=
  saving_rate_below_alpha (1 / 2) (1 / 2) 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- NEGATIVE for `saving_rate_below_alpha`, dropping the single named
hypothesis `hβ1` (`β < 1`) in the same model with `β = 2` in place of
`β = 1 / 2`; `hα`, `hβ` and `hδ0` still hold. The investment rate is
then `1 * ((1 / 2) * 2 / (1 - 2 * (1 - 1))) = 1`, which is not below
`α = 1 / 2`, so the conclusion fails. -/
theorem saving_rate_below_alpha_NEGATIVE :
    ¬ ∀ α β δ : ℝ, 0 < α → 0 < β → 0 ≤ δ →
      δ * (α * β / (1 - β * (1 - δ))) < α := by
  intro h
  have h1 := h (1 / 2) 2 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1

end SavingRate

#print axioms SavingRate.consumption_share
#print axioms SavingRate.saving_rate_below_alpha
#print axioms SavingRate.saving_rate_below_alpha_witness
#print axioms SavingRate.saving_rate_below_alpha_NEGATIVE
