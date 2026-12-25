/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopWitness

/-!
# Income paid from measured output

`CompleteLoopWitness` pays orders from confirmed output, but a household's
income there is still its share of true output. This file is the remainder:
income itself is the household's labour part of the wage share of what is
confirmed, not of what was produced.

## PROVED

- `measured_income_le`: at a `Witnessed` node, with labour parts nonnegative
  and the wage factor nonnegative, no household's measured income exceeds
  its true income `(nums V plain z).2 j n`. This applies
  `CompleteLoopWitness.Witnessed.safe`, it does not reprove it.
- `measured_income_sum`: when labour parts add to one, measured incomes add
  up to the wage factor times confirmed output, exactly.
- `measured_shortfall_le`: the total shortfall against the true wage bill is
  at most the wage factor times `4 * ε` times true output. This applies
  `CompleteLoopWitness.Witnessed.short` and `CompleteLoopWitness.gap_le`.
- `measured_witness`: concrete readings. With `ε = 1 / 10`, true output
  `100`, readings `90` and `110`, confirmed output is `900 / 11`, safe and
  within the shortfall bound, by `confirmed_safe` and `confirmed_low`.

## NEGATIVE

- `measured_overpay_NEGATIVE`: drop the near reader. When every reading is
  wrong together above the bound, confirmed output exceeds true output
  (`agree_wrong_NEGATIVE`), so measured income overpays the true wage bill.
  Income from readings alone cannot be both exact and safe.
- `measured_exact_NEGATIVE`: with `ε > 0` and a low near reading, confirmed
  output is strictly below true output, so measured income is strictly
  below true income for a household with positive labour. Exact true income
  from readings is not available; the shortfall is real, and in the Witness
  it is held in claims (`Witnessed.kept`), not paid as income.

## Limits

- PARTIAL: this is income at one witnessed node. A vote equilibrium in
  which households plan against measured incomes, knowing readings only,
  is OPEN. Nothing here changes `witness_no_last_date`, whose households
  still know true output.
-/

namespace CompleteLoopMeasuredIncome

open Finset
open CompleteLoopWitness CompleteLoopVoteTree

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ} {n : Nd} {ε q : ℝ}

/-- The wage factor at a node: labour's share less its part of the levy.
True wages are this times true output (`wgN`); measured wages are this
times confirmed output. -/
noncomputable def wageFactor (V : VTree Nd I κ J) (z : Plan Nd) (n : Nd) : ℝ :=
  V.prod.ω - (1 - z n 2) * V.lam n

/-- Household `j`'s income when income is paid from measured output `q`:
its labour part of the wage share of `q`, not of true output. -/
noncomputable def measuredIncome (V : VTree Nd I κ J) (z : Plan Nd) (q : ℝ)
    (j : I) (n : Nd) : ℝ :=
  V.lab j n * (wageFactor V z n * q)

/-- True income is the same formula at true output. -/
theorem true_income_eq (j : I) :
    (nums V plain z).2 j n = V.lab j n * (wageFactor V z n * yN V plain z n) := rfl

/-- **Measured income never exceeds true income (PROVED)** at a witnessed
node, when labour parts and the wage factor are nonnegative. -/
theorem measured_income_le (h : Witnessed V z a ε q n)
    (hlab : ∀ j, 0 ≤ V.lab j n) (hw : 0 ≤ wageFactor V z n) (j : I) :
    measuredIncome V z q j n ≤ (nums V plain z).2 j n := by
  rw [true_income_eq]
  unfold measuredIncome
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.safe hw) (hlab j)

/-- **Measured incomes add up to the wage share of confirmed output
(PROVED)**, when labour parts add to one. -/
theorem measured_income_sum (hlab : ∑ j, V.lab j n = 1) :
    ∑ j, measuredIncome V z q j n = wageFactor V z n * q := by
  unfold measuredIncome
  rw [← sum_mul, hlab, one_mul]

/-- **The shortfall is at most `4ε` of the true wage bill (PROVED).**
Total measured income falls short of the wage factor times true output by
at most the wage factor times `4 * ε` times true output. -/
theorem measured_shortfall_le (h : Witnessed V z a ε q n)
    (hlab : ∑ j, V.lab j n = 1) (hw : 0 ≤ wageFactor V z n)
    (hε : 0 ≤ ε) (hY : 0 ≤ yN V plain z n) :
    wageFactor V z n * yN V plain z n - ∑ j, measuredIncome V z q j n
      ≤ wageFactor V z n * (4 * ε * yN V plain z n) := by
  rw [measured_income_sum hlab]
  have hgap := gap_le (ε := ε) hε
  have hshort := h.short
  have h1 : (1 - ((1 - ε) / (1 + ε)) ^ 2) * yN V plain z n
      ≤ 4 * ε * yN V plain z n :=
    mul_le_mul_of_nonneg_right (by linarith [hgap]) hY
  have h2 : yN V plain z n - q ≤ 4 * ε * yN V plain z n := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hw
  linarith

/-- **Witness (PROVED).** Two readers, `ε = 1 / 10`, true output `100`,
readings `90` and `110`: confirmed output is safe, within the bound, and
the wage bill paid from it at wage factor `1 / 2` is below the true one. -/
theorem measured_witness :
    confirmed (1 / 10) ![90, 110] 0 ≤ 100 ∧
    ((1 - 1 / 10) / (1 + 1 / 10)) ^ 2 * 100 ≤ confirmed (1 / 10) ![90, 110] 0 ∧
    (1 / 2 : ℝ) * confirmed (1 / 10) ![90, 110] 0 < 1 / 2 * 100 := by
  have hnear : ∃ i, Near (1 / 10) 100 ((![90, 110] : Fin 2 → ℝ) i) :=
    ⟨0, by simp [Near]; norm_num⟩
  have hcalm : Calm (1 / 10) (![90, 110] : Fin 2 → ℝ) := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp <;> norm_num
  have hsafe := confirmed_safe (m := ![90, 110]) (m' := 0) (by norm_num) hnear
    (fun hc => absurd hcalm hc)
  have hlow := confirmed_low (m := ![90, 110]) (m' := 0) (by norm_num) (by norm_num)
    (by norm_num) hnear (fun hc => absurd hcalm hc)
  refine ⟨hsafe, hlow, ?_⟩
  have hlt : confirmed (1 / 10) ![90, 110] 0 < 100 := by
    unfold confirmed low
    rw [ite_eq_left hcalm]
    have hmin : univ.inf' univ_nonempty (![90, 110] : Fin 2 → ℝ) = 90 := by
      apply le_antisymm
      · exact inf'_le _ (mem_univ 0) |>.trans_eq (by simp)
      · apply le_inf'
        intro i _
        fin_cases i <;> simp <;> norm_num
    rw [hmin]; norm_num
  linarith

/-- **NEGATIVE: no near reader, measured income overpays (PROVED).**
Every reading is `c` times output with `c > 1 + ε`; they agree, no pause
comes, confirmed output exceeds true output, and at any positive wage
factor the measured wage bill exceeds the true wage bill. -/
theorem measured_overpay_NEGATIVE {R : Type*} [Fintype R] [Nonempty R]
    {Y c w : ℝ} (hε : 0 ≤ ε) (hY : 0 < Y) (hc : 1 + ε < c) (hw : 0 < w) :
    w * Y < w * confirmed ε (fun _ : R => c * Y) 0 :=
  mul_lt_mul_of_pos_left (agree_wrong_NEGATIVE hε hY hc).2 hw

/-- **NEGATIVE: exact true income from readings is not available
(PROVED).** With a low near reading and `ε > 0`, confirmed output is
strictly below true output, so a household with positive labour is paid
strictly less than its true income. -/
theorem measured_exact_NEGATIVE {Y w lab : ℝ} (hε : 0 < ε) (hY : 0 < Y)
    (hw : 0 < w) (hlab : 0 < lab) :
    lab * (w * confirmed ε (fun _ : Fin 1 => (1 - ε) * Y) 0) < lab * (w * Y) := by
  have hcalm : Calm ε (fun _ : Fin 1 => (1 - ε) * Y) := by
    intro i k
    have hnn : 0 ≤ (1 - ε) * Y ∨ (1 - ε) * Y ≤ 0 := le_total 0 _
    rcases hnn with h | h <;> nlinarith [hε.le]
  have hlt : confirmed ε (fun _ : Fin 1 => (1 - ε) * Y) 0 < Y := by
    unfold confirmed low
    rw [ite_eq_left hcalm, inf'_const]
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]
    nlinarith [mul_pos hε hY]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt hw) hlab

end CompleteLoopMeasuredIncome

#print axioms CompleteLoopMeasuredIncome.measured_income_le
#print axioms CompleteLoopMeasuredIncome.measured_income_sum
#print axioms CompleteLoopMeasuredIncome.measured_shortfall_le
#print axioms CompleteLoopMeasuredIncome.measured_witness
#print axioms CompleteLoopMeasuredIncome.measured_overpay_NEGATIVE
#print axioms CompleteLoopMeasuredIncome.measured_exact_NEGATIVE
