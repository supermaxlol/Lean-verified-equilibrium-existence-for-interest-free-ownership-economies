/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DepreciationGolden

/-!
# The capital-output ratio (Stage 936)

**Status: PROVED.**

At the stationary capital stock `K*_δ` of Stage 922:

* `kstar_pow`: `K*_δ^(1 - α) = α A β / (1 - β (1 - δ))`.
* `capital_output`: `K*_δ / Y = α β / (1 - β (1 - δ))`, where `Y = A K*_δ^α`.

So the ratio of capital to output depends only on the capital share `α`, patience `β` and wear
`δ`. Productivity `A` changes the scale of the economy, not this ratio.

**Not claimed here.** Paths away from the stationary state.
-/

noncomputable section

namespace CapitalOutput
open ModifiedGoldenRule DepreciationGolden

theorem kstar_pow (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    kstar_d α A β δ ^ (1 - α) = α * A * β / (1 - β * (1 - δ)) := by
  have hD := D_pos β δ hβ hβ1 hδ0
  have hx : 0 < α * A * β / (1 - β * (1 - δ)) := div_pos (by positivity) hD
  unfold kstar_d
  rw [← Real.rpow_mul hx.le, one_div_mul_cancel (by linarith : (1 - α) ≠ 0), Real.rpow_one]

theorem capital_output (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    kstar_d α A β δ / (A * kstar_d α A β δ ^ α) = α * β / (1 - β * (1 - δ)) := by
  have hD := D_pos β δ hβ hβ1 hδ0
  have hK := kstar_d_pos α A β δ hα hA hβ hβ1 hδ0
  have h2 : kstar_d α A β δ / kstar_d α A β δ ^ α = kstar_d α A β δ ^ (1 - α) := by
    rw [Real.rpow_sub hK, Real.rpow_one]
  rw [mul_comm A, ← div_div, h2, kstar_pow α A β δ hα hα1 hA hβ hβ1 hδ0]
  field_simp

/-- Concrete witness for `capital_output`, applied by name at
`α = 1 / 2`, `A = 2`, `β = 1 / 2` and `δ = 0`. -/
theorem capital_output_witness :
    kstar_d (1 / 2) 2 (1 / 2) 0 / (2 * kstar_d (1 / 2) 2 (1 / 2) 0 ^ (1 / 2 : ℝ)) =
      (1 / 2) * (1 / 2) / (1 - (1 / 2) * (1 - 0)) :=
  capital_output (1 / 2) 2 (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- NEGATIVE for `capital_output`, dropping the single named hypothesis
`hβ1` (`β < 1`) in the same model with `β = 2` in place of `β = 1 / 2`;
`hα`, `hα1`, `hA`, `hβ` and `hδ0` still hold. Here
`kstar_d (1 / 2) 2 2 0 = (-2) ^ 2 = 4`, so the capital-output ratio is
`4 / (2 * 4 ^ (1 / 2)) = 1`, while the formula gives
`(1 / 2) * 2 / (1 - 2 * (1 - 0)) = -1`, so the conclusion fails. -/
theorem capital_output_NEGATIVE :
    ¬ kstar_d (1 / 2) 2 2 0 / (2 * kstar_d (1 / 2) 2 2 0 ^ (1 / 2 : ℝ)) =
      (1 / 2) * 2 / (1 - 2 * (1 - 0)) := by
  have hk : kstar_d (1 / 2 : ℝ) 2 2 0 = 4 := by
    unfold kstar_d
    rw [show ((1 / 2 : ℝ) * 2 * 2 / (1 - 2 * (1 - 0))) = -2 by norm_num,
      show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num, Real.rpow_two]
    norm_num
  have hsqrt : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hk, hsqrt]
  norm_num

end CapitalOutput

#print axioms CapitalOutput.kstar_pow
#print axioms CapitalOutput.capital_output
#print axioms CapitalOutput.capital_output_witness
#print axioms CapitalOutput.capital_output_NEGATIVE
