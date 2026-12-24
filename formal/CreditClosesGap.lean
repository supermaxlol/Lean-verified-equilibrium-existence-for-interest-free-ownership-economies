/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import CashTransferFormula

/-!
# Interest-free credit to bidders closes the gap (Stage 900)

**Status: PARTIAL.**

Stage 894 left borrowing to bid open. Here bidders may add an interest-free credit line `B ≥ 0`
to their cash `C`. The credit is repaid at face value, so it changes nothing else in the model.

* `credit_closes`: if `C + B ≥ λγ p*`, the price is `p*` and nobody gains at holders' expense.
* `min_credit_suffices`: the credit `B* = max 0 (λγ p* - C)` is enough.
* `less_credit_fails`: any smaller credit leaves the price strictly below `p*`.
* `credit_shrinks_transfer`: while short, each extra unit of credit lowers the transfer.

So `B*` is the exact credit needed to remove the shortfall transfer.

**Not claimed.** Credit that charges interest; who supplies the credit and at what risk.
-/

noncomputable section

namespace CreditClosesGap

open NoArbitrageIssue CashLimitedIssue CashTransferFormula

theorem credit_closes (V0 γ lam C B : ℝ) (hγ : 0 < γ) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (hCB : lam * γ * pstar V0 γ lam ≤ C + B) :
    cashPrice V0 γ lam (C + B) = pstar V0 γ lam
      ∧ buyerGain V0 γ lam (cashPrice V0 γ lam (C + B)) = 0 :=
  cash_enough V0 γ lam (C + B) hγ hl hl1 hCB

theorem min_credit_suffices (V0 γ lam C : ℝ) :
    lam * γ * pstar V0 γ lam ≤ C + max 0 (lam * γ * pstar V0 γ lam - C) := by
  have := le_max_right 0 (lam * γ * pstar V0 γ lam - C)
  linarith

theorem min_credit_nonneg (V0 γ lam C : ℝ) : 0 ≤ max 0 (lam * γ * pstar V0 γ lam - C) :=
  le_max_left _ _

theorem less_credit_fails (V0 γ lam C B : ℝ) (hγ : 0 < γ) (hl : 0 < lam)
    (hB : B < lam * γ * pstar V0 γ lam - C) :
    cashPrice V0 γ lam (C + B) < pstar V0 γ lam := by
  obtain ⟨hc, hp⟩ := cash_short_price V0 γ lam (C + B) hγ hl (by linarith)
  rw [hc]; exact hp

theorem credit_shrinks_transfer (V0 γ lam C B1 B2 : ℝ) (hγ : 0 < γ) (hl : 0 < lam)
    (hl1 : lam ≤ 1) (h12 : B1 ≤ B2) (hB2 : C + B2 < lam * γ * pstar V0 γ lam) :
    buyerGain V0 γ lam (cashPrice V0 γ lam (C + B2))
      ≤ buyerGain V0 γ lam (cashPrice V0 γ lam (C + B1)) :=
  transfer_antitone V0 γ lam (C + B1) (C + B2) hγ hl hl1 (by linarith) hB2

/-- Concrete witness for `credit_closes`, applied by name at
`V0 = 3`, `γ = 1`, `lam = 1 / 2`, cash `C = 1 / 2` and credit
`B = 1 / 2`, so `C + B = 1 = lam * γ * pstar 3 1 (1 / 2)`: the price
is `pstar` and the buyer gain is zero. -/
theorem credit_closes_witness :
    cashPrice 3 1 (1 / 2) (1 / 2 + 1 / 2) = pstar 3 1 (1 / 2) ∧
      buyerGain 3 1 (1 / 2) (cashPrice 3 1 (1 / 2) (1 / 2 + 1 / 2)) = 0 := by
  have hpstar : pstar 3 1 (1 / 2) = 2 := by
    unfold pstar
    norm_num
  exact credit_closes 3 1 (1 / 2) (1 / 2) (1 / 2) one_pos (by norm_num)
    (by norm_num) (by rw [hpstar]; norm_num)

/-- NEGATIVE for `credit_closes`, dropping the single named hypothesis
`hCB` (`lam * γ * pstar V0 γ lam ≤ C + B`). The model is the witness
model with credit `B = 0` in place of `B = 1 / 2`; every other
parameter and hypothesis is unchanged. The conclusion is false: by
`less_credit_fails` the price stays strictly below `pstar`. -/
theorem credit_closes_NEGATIVE :
    cashPrice 3 1 (1 / 2) (1 / 2 + 0) ≠ pstar 3 1 (1 / 2) := by
  have hpstar : pstar 3 1 (1 / 2) = 2 := by
    unfold pstar
    norm_num
  exact ne_of_lt (less_credit_fails 3 1 (1 / 2) (1 / 2) 0 one_pos
    (by norm_num) (by rw [hpstar]; norm_num))

end CreditClosesGap

end

#print axioms CreditClosesGap.credit_closes
#print axioms CreditClosesGap.min_credit_suffices
#print axioms CreditClosesGap.min_credit_nonneg
#print axioms CreditClosesGap.less_credit_fails
#print axioms CreditClosesGap.credit_shrinks_transfer
#print axioms CreditClosesGap.credit_closes_witness
#print axioms CreditClosesGap.credit_closes_NEGATIVE
