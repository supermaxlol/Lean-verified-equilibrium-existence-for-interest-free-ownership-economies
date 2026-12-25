/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ProductionHolder
import WageGrant

/-!

**Status: PROVED.**
# Better technology raises wages, not the return (Stage 935)

Compare two stationary economies (Stages 917 and 921) that differ only in productivity `A`.

* `kstar_mono_A`: higher `A` gives a strictly larger capital stock `K*`.
* `wage_mono_A`: higher `A` gives a strictly higher wage `(1 - α) A K*^α`.
* `return_same`: the gross return `R*` is the same in both. It is pinned by patience,
  `b R* = 1`, whatever the technology.

So in the stationary state a gain in productivity goes to wages and to a larger stock of
capital. It does not raise the rate the holder earns.

**Not claimed here.** The path from one technology to the other.
-/

noncomputable section

namespace TFPSpillover
open ModifiedGoldenRule ProductionHolder WageGrant

theorem kstar_mono_A (α A1 A2 b : ℝ) (hα : 0 < α) (hα1 : α < 1) (h1 : 0 < A1) (h12 : A1 < A2)
    (hb : 0 < b) (hb1 : b < 1) : kstar α A1 b < kstar α A2 b := by
  have hd : 0 < 1 - b := by linarith
  have hαb : 0 < α * b := mul_pos hα hb
  have hn1 : 0 < α * A1 * b := by positivity
  have s : α * A1 * b / (1 - b) < α * A2 * b / (1 - b) :=
    (div_lt_div_iff_of_pos_right hd).2 (by nlinarith)
  unfold kstar
  exact Real.rpow_lt_rpow (div_pos hn1 hd).le s (div_pos one_pos (by linarith))

theorem wage_mono_A (α A1 A2 b : ℝ) (hα : 0 < α) (hα1 : α < 1) (h1 : 0 < A1) (h12 : A1 < A2)
    (hb : 0 < b) (hb1 : b < 1) :
    wage α A1 (kstar α A1 b) < wage α A2 (kstar α A2 b) := by
  have hK1 := kstar_pos α A1 b hα h1 hb hb1
  have hk := Real.rpow_lt_rpow hK1.le (kstar_mono_A α A1 A2 b hα hα1 h1 h12 hb hb1) hα
  have p2 : 0 < kstar α A2 b ^ α :=
    Real.rpow_pos_of_pos (kstar_pos α A2 b hα (by linarith) hb hb1) α
  have ha : 0 < 1 - α := by linarith
  unfold wage
  calc (1 - α) * A1 * kstar α A1 b ^ α < (1 - α) * A1 * kstar α A2 b ^ α :=
        mul_lt_mul_of_pos_left hk (mul_pos ha h1)
    _ < (1 - α) * A2 * kstar α A2 b ^ α :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h12 ha) p2

theorem return_same (α A1 A2 b : ℝ) (hα : 0 < α) (hα1 : α < 1) (h1 : 0 < A1) (h2 : 0 < A2)
    (hb : 0 < b) (hb1 : b < 1) : rstar α A1 b = rstar α A2 b := by
  have e1 := rstar_patient α A1 b hα hα1 h1 hb hb1
  have e2 := rstar_patient α A2 b hα hα1 h2 hb hb1
  exact mul_left_cancel₀ hb.ne' (e1.trans e2.symm)

/-- Concrete witness for `wage_mono_A`, applied by name at `α = 1 / 2`,
`A1 = 2`, `A2 = 4` and `b = 1 / 2`. -/
theorem wage_mono_A_witness :
    wage (1 / 2) 2 (kstar (1 / 2) 2 (1 / 2)) <
      wage (1 / 2) 4 (kstar (1 / 2) 4 (1 / 2)) :=
  wage_mono_A (1 / 2) 2 4 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- NEGATIVE for `wage_mono_A`, dropping the single named hypothesis
`h12` (`A1 < A2`) in the same model with the productivities swapped,
`A1 = 4` and `A2 = 2`; `hα`, `hα1`, `h1`, `hb` and `hb1` still hold.
Here `kstar (1 / 2) 4 (1 / 2) = 4` with wage `4`, while
`kstar (1 / 2) 2 (1 / 2) = 1` with wage `1`, so the conclusion
`4 < 1` fails. -/
theorem wage_mono_A_NEGATIVE :
    ¬ wage (1 / 2) 4 (kstar (1 / 2) 4 (1 / 2)) <
      wage (1 / 2) 2 (kstar (1 / 2) 2 (1 / 2)) := by
  have hk4 : kstar (1 / 2 : ℝ) 4 (1 / 2) = 4 := by
    unfold kstar
    rw [show ((1 / 2 : ℝ) * 4 * (1 / 2) / (1 - 1 / 2)) = 2 by norm_num,
      show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num, Real.rpow_two]
    norm_num
  have hk2 : kstar (1 / 2 : ℝ) 2 (1 / 2) = 1 := by
    unfold kstar
    rw [show ((1 / 2 : ℝ) * 2 * (1 / 2) / (1 - 1 / 2)) = 1 by norm_num, Real.one_rpow]
  have hsqrt : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hw4 : wage (1 / 2 : ℝ) 4 (kstar (1 / 2) 4 (1 / 2)) = 4 := by
    rw [hk4]
    unfold wage
    rw [hsqrt]
    norm_num
  have hw2 : wage (1 / 2 : ℝ) 2 (kstar (1 / 2) 2 (1 / 2)) = 1 := by
    rw [hk2]
    unfold wage
    rw [Real.one_rpow]
    norm_num
  rw [hw4, hw2]
  norm_num

end TFPSpillover

#print axioms TFPSpillover.kstar_mono_A
#print axioms TFPSpillover.wage_mono_A
#print axioms TFPSpillover.return_same
#print axioms TFPSpillover.wage_mono_A_witness
#print axioms TFPSpillover.wage_mono_A_NEGATIVE
