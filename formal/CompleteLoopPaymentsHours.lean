/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHours

/-!
# Payments change hours — PARTIAL

## 104. Payments change hours
A debtor that gives the part `c` of its wages keeps net pay `(1 - c) * y`
per hour (goods per hour) and, at the hours preference of
`CompleteLoopHours` (`hrs`, `hrs_best`), works strictly fewer hours than at
`y`, when `0 < c < 1` and `y > 0`. The lender receives the part given; that
receiver is not modelled here. On main, `CompleteLoopDebtToOwnership` keeps
hours fixed and lists chosen hours as OPEN; no theorem there joins its
payments to `hrs`. OPEN here too: the joint equilibrium in which hours,
output, wages and votes all move. The debtor bears the payment and the lost
hours; who gains from the price and vote moves is not claimed.
-/

namespace CompleteLoopPaymentsHours

/-- **Payments cut hours (PROVED, one household).** Giving the part `c` of
wages leaves net pay `(1 - c) * y`; chosen hours fall strictly. Reuses
`CompleteLoopHours.hrs`. -/
theorem hours_fall {ψ χ y c : ℝ} (hψ : 0 < ψ) (hχ : 0 < χ) (hy : 0 < y)
    (hc0 : 0 < c) (hc1 : c < 1) :
    CompleteLoopHours.hrs ψ χ ((1 - c) * y) < CompleteLoopHours.hrs ψ χ y := by
  unfold CompleteLoopHours.hrs
  apply Real.rpow_lt_rpow _ _ hψ
  · exact div_nonneg (mul_nonneg (by linarith) hy.le) hχ.le
  · apply div_lt_div_of_pos_right _ hχ
    nlinarith

/-- **The hours after payment are still the best hours (PROVED by reuse).**
At net pay `(1 - c) * y` no other hours beat the chosen ones, by
`CompleteLoopHours.hrs_best` applied by name. -/
theorem hours_best_after_payment {ψ χ y c : ℝ} (hψ : 0 < ψ) (hχ : 0 < χ)
    (hy : 0 < y) (hc1 : c ≤ 1) {n : ℝ} (hn : 0 ≤ n) :
    (1 - c) * y * n - CompleteLoopHours.cost ψ χ n
      ≤ (1 - c) * y * CompleteLoopHours.hrs ψ χ ((1 - c) * y)
        - CompleteLoopHours.cost ψ χ (CompleteLoopHours.hrs ψ χ ((1 - c) * y)) :=
  (CompleteLoopHours.hrs_best hψ hχ
    (mul_nonneg (by linarith) hy.le) hn).1

/-- **NEGATIVE 104.** At `c = 0` hours do not move: a positive part is
needed for the strict fall. -/
theorem hours_NEGATIVE {ψ χ y : ℝ} :
    CompleteLoopHours.hrs ψ χ ((1 - 0) * y) = CompleteLoopHours.hrs ψ χ y := by
  norm_num

/-- Witness 104: half of wages given, `ψ = χ = y = 1`, hours `1/2 < 1`,
applying the headline at concrete numbers. -/
theorem hours_witness :
    CompleteLoopHours.hrs 1 1 ((1 - 1 / 2) * 1) = 1 / 2 ∧
    CompleteLoopHours.hrs 1 1 1 = 1 ∧
    CompleteLoopHours.hrs 1 1 ((1 - 1 / 2) * 1)
      < CompleteLoopHours.hrs 1 1 1 := by
  refine ⟨?_, ?_, hours_fall (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)⟩
  · simp only [CompleteLoopHours.hrs, Real.rpow_one]
    norm_num
  · simp only [CompleteLoopHours.hrs, Real.rpow_one]
    norm_num

end CompleteLoopPaymentsHours

#print axioms CompleteLoopPaymentsHours.hours_fall
#print axioms CompleteLoopPaymentsHours.hours_best_after_payment
#print axioms CompleteLoopPaymentsHours.hours_NEGATIVE
