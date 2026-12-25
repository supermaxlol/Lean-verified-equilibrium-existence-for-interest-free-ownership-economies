/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopDebtToOwnership

/-!
# A loan limit that shrinks to zero, and fixed-interest loans

## 100. A loan limit that shrinks to zero — PARTIAL
Static limits are on branch `closure-next-debt-overhang`
(`CompleteLoopBorrowLimit.slack_same`, `CompleteLoopLoansUsed.loans_used`),
not on main, and are not reproved here. Here only the dated schedule
arithmetic that branch does not state: debt (claims) held under a limit
`b t` with `b t → 0` itself tends to zero; the lender receives the paydown
in claims. NEGATIVE: a limit that does not shrink lets debt stay. OPEN:
equilibrium for a dated shrinking limit in every core economy, and
existence for a positive static limit in every economy.

## 101. Fixed-interest loans — PARTIAL / NEGATIVE
Branch loans are claims-loans, not a fixed-interest bond, and no
fixed-rate bond sits in an equilibrium on main or that branch. Here a
fixed-rate debt (goods) paid below its first interest by a fixed amount
passes every bound, reusing `CompleteLoopDebtToOwnership.rate_NEGATIVE`
by name; paid above it, it falls by a fixed amount a date while no larger
than at the start. The debtor bears the interest; the lender bears
nothing while paid. OPEN: equilibrium with a fixed-interest bond,
production, infinite horizon and general CRRA.
-/

namespace CompleteLoopFixedRateLimit

open Filter Topology

/-! ## 100: a limit that shrinks to zero -/

/-- **Shrinking limit forces debt to zero (PROVED, schedule arithmetic).**
Debt in claims, never negative and never above a limit `b t → 0`, tends to
zero. The lender receives the paydown in claims. -/
theorem debt_tendsto_zero {debt b : ℕ → ℝ} (h0 : ∀ t, 0 ≤ debt t)
    (hb : ∀ t, debt t ≤ b t) (hlim : Tendsto b atTop (𝓝 0)) :
    Tendsto debt atTop (𝓝 0) :=
  squeeze_zero h0 hb hlim

/-- **NEGATIVE 100.** A limit that does not shrink lets debt stay: at limit
one for ever, debt one for ever obeys it and does not tend to zero. -/
theorem shrink_NEGATIVE :
    (∀ t : ℕ, (1 : ℝ) ≤ 1) ∧ ¬ Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
  refine ⟨fun _ => le_rfl, ?_⟩
  simp

/-- Witness 100: limit `1 / (t + 1)`, debt under it tends to zero,
applying the headline at a concrete schedule. -/
theorem shrink_witness {debt : ℕ → ℝ} (h0 : ∀ t, 0 ≤ debt t)
    (hb : ∀ t, debt t ≤ 1 / (t + 1 : ℝ)) : Tendsto debt atTop (𝓝 0) := by
  refine debt_tendsto_zero h0 hb ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-! ## 101: fixed-interest loans -/

/-- **Fixed interest, paid too little (PROVED by reuse).** Debt in goods at
fixed rate `r`, paid at most `r * R 0 - m` a date: it passes every bound.
This is `CompleteLoopDebtToOwnership.rate_NEGATIVE` applied by name; the
debtor bears the interest and the lender is never paid down. -/
theorem fixed_rate_NEGATIVE {R p : ℕ → ℝ} {r m : ℝ} (hr : 0 ≤ r) (hm : 0 < m)
    (hR : ∀ t, R (t + 1) = (1 + r) * R t - p t) (hp : ∀ t, p t ≤ r * R 0 - m)
    (B : ℝ) : ∃ t, B < R t :=
  CompleteLoopDebtToOwnership.rate_NEGATIVE hr hm hR hp B

/-- **Fixed interest, paid enough (PROVED, path arithmetic).** Paid at
least the first interest plus `m > 0` a date, the debt falls by at least
`m` a date while it is no larger than at the start. Receiver: the lender,
in goods. -/
theorem fixed_rate_falls {R p : ℕ → ℝ} {r m : ℝ} (hr : 0 ≤ r) (hm : 0 < m)
    (hR : ∀ t, R (t + 1) = (1 + r) * R t - p t) (hp : ∀ t, r * R 0 + m ≤ p t)
    (t : ℕ) (hRt : R t ≤ R 0) : R (t + 1) ≤ R t - m := by
  rw [hR]
  have h1 : r * R t ≤ r * R 0 := mul_le_mul_of_nonneg_left hRt hr
  have h2 := hp t
  linarith

/-- Witness 101: rate `1/10`, 100 owed, 9 paid a date is below first
interest 10 by 1, so the debt passes 1000, applying the headline. -/
theorem fixed_rate_witness {R : ℕ → ℝ}
    (hR : ∀ t, R (t + 1) = (1 + 1 / 10) * R t - 9) (h0 : R 0 = 100) :
    ∃ t, 1000 < R t := by
  refine fixed_rate_NEGATIVE (R := R) (p := fun _ => 9) (r := 1 / 10)
    (m := 1) (by norm_num) (by norm_num)
    hR (fun t => ?_) 1000
  rw [h0]; norm_num

end CompleteLoopFixedRateLimit

#print axioms CompleteLoopFixedRateLimit.debt_tendsto_zero
#print axioms CompleteLoopFixedRateLimit.shrink_NEGATIVE
#print axioms CompleteLoopFixedRateLimit.fixed_rate_NEGATIVE
#print axioms CompleteLoopFixedRateLimit.fixed_rate_falls
