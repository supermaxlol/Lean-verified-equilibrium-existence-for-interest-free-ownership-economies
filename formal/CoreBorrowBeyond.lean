/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopDebtToOwnership

/-!
# Borrowing beyond the special cases: the exact limit against future wages

Item 99. Reuse, exact, and what each special case leaves out:
`CompleteLoopDebtOverhang.small_debts_clear` (loans clear when each debtor's
first claims already cover what it owes: borrowing against claims in hand),
`CompleteLoopDebtOverhang.too_much_debt` (very large loans paid in full leave
no clearing returns), `CompleteLoopDebtToOwnership.path_loop` (old loans of
any size settled by pledged claims and parts of wages, the rest written
off: nobody chooses to borrow there), `HeteroCRRADebt.hetero_crra_issuer_holder`
(debt is traded at one date when risk attitudes differ; existence not
proved there), `DebtRegimeEquilibrium.arbitrage_trichotomy` and
`debt_equilibrium_from_supplied_parts` (a supplied debt path over an older
equilibrium, quoted rate, no cleared rate). None is re-proved here;
`CompleteLoopDebtToOwnership.rate_NEGATIVE` is applied by name.

The remainder attempted: a person with no claims who really borrows against
future wages. Debt `D t` gathers interest at rate `r ≥ 0` and is paid a
fixed amount `p` a date out of wages, `D (t+1) = (1 + r) * D t - p`. What
payment retires it, and what payment never does?

## Results

- `payoff_of_above_interest` (**PROVED**): paying the first interest plus any
  fixed amount `m > 0` retires the debt by a date one can name: the debt
  falls by at least `m` a date until it is gone. So borrowing against
  future wages works exactly when the wage part can carry interest plus
  something.
- `interest_only` (**PROVED**): paying exactly the first interest keeps the
  debt at its starting size for good. It is carried, never retired.
- `borrowing_limit` (**PROVED**): if the wage part available is at most `M`
  and must carry interest plus `m`, then `D 0 ≤ (M - m) / r` when `r > 0`.
  The most a person with no claims can really borrow is set by wages, the
  rate, and the margin above interest, not by claims in hand.
- `borrow_witness` (**PROVED**): numbers, applying payoff and interest only.

## NEGATIVE

- `below_interest_NEGATIVE` (**PROVED**, applying
  `CompleteLoopDebtToOwnership.rate_NEGATIVE` by name): paying below the
  first interest by a fixed amount makes the debt pass every bound. The
  margin above interest cannot be dropped; at exactly interest it is never
  retired (`interest_only`).

## Limits

- **PARTIAL / OPEN**: borrowing inside the core's vote equilibrium is not
  built here: no lender choosing to lend at a cleared rate, no borrower
  choosing the amount against chosen hours, no default choice, and no join
  to `path_loop` with new loans during the path. What is proved is the exact
  arithmetic boundary any such equilibrium must respect. Whether lenders
  agree, and what rate clears, stay open, as in `DebtRegimeEquilibrium`.
- Wages here are a fixed payment capacity. Risky wages, where the part paid
  shares the risk, are the `path_loop` form and are not redone.
-/

namespace CoreBorrowBeyond

variable {D : ℕ → ℝ} {r p : ℝ}

/-- **Paying above interest retires the debt (PROVED).** The payment is the
first interest plus `m > 0`; the debt falls by at least `m` a date. -/
theorem payoff_of_above_interest (hr : 0 ≤ r) {m : ℝ} (hm : 0 < m)
    (hD : ∀ t, D (t + 1) = (1 + r) * D t - p) (hp : p = r * D 0 + m) :
    ∃ t, D t ≤ 0 := by
  have key : ∀ t : ℕ, D t ≤ D 0 - t * m := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hD t, hp]
      have h1 : r * D t ≤ r * (D 0 - t * m) :=
        mul_le_mul_of_nonneg_left ih hr
      have h2 : (0:ℝ) ≤ r * (t * m) :=
        mul_nonneg hr (mul_nonneg (Nat.cast_nonneg t) hm.le)
      push_cast
      nlinarith
  obtain ⟨t, ht⟩ := exists_nat_gt (D 0 / m)
  rw [div_lt_iff₀ hm] at ht
  exact ⟨t, by have := key t; linarith⟩

/-- **Interest only carries the debt for good (PROVED).** -/
theorem interest_only (hD : ∀ t, D (t + 1) = (1 + r) * D t - p)
    (hp : p = r * D 0) :
    ∀ t, D t = D 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [hD t, ih, hp]; ring

/-- **NEGATIVE: below interest (PROVED by
`CompleteLoopDebtToOwnership.rate_NEGATIVE`).** Paying below the first
interest by a fixed amount makes the debt pass every bound. -/
theorem below_interest_NEGATIVE (hr : 0 ≤ r) {m : ℝ} (hm : 0 < m)
    (hD : ∀ t, D (t + 1) = (1 + r) * D t - p) (hp : p ≤ r * D 0 - m)
    (B : ℝ) :
    ∃ t, B < D t :=
  CompleteLoopDebtToOwnership.rate_NEGATIVE hr hm hD (fun _ => hp) B

/-- **The borrowing limit against wages (PROVED).** A payment capacity of
`M` that must carry interest plus `m` bounds the starting debt. -/
theorem borrowing_limit (hr : 0 < r) {m M : ℝ}
    (hp : p = r * D 0 + m) (hM : p ≤ M) :
    D 0 ≤ (M - m) / r := by
  rw [le_div_iff₀ hr]
  linarith [hp ▸ hM]

/-- **Witness (PROVED).** Debt `100` at rate `1 / 10`: paying `15` a date
retires it; paying `10` carries it at `100` for good; paying `5` passes
every bound. -/
theorem borrow_witness :
    (∃ D : ℕ → ℝ, D 0 = 100 ∧
      (∀ t, D (t + 1) = (1 + 1/10) * D t - 15) ∧ ∃ t, D t ≤ 0) ∧
    (∃ D : ℕ → ℝ, D 0 = 100 ∧
      (∀ t, D (t + 1) = (1 + 1/10) * D t - 10) ∧ ∀ t, D t = 100) ∧
    (∀ B : ℝ, ∃ D : ℕ → ℝ, D 0 = 100 ∧
      (∀ t, D (t + 1) = (1 + 1/10) * D t - 5) ∧ ∃ t, B < D t) := by
  -- The debt path for a fixed payment, built by recursion.
  let path : ℝ → ℕ → ℝ := fun q t =>
    Nat.rec (motive := fun _ => ℝ) 100 (fun _ d => (1 + 1/10) * d - q) t
  have hpath : ∀ q t, path q (t + 1) = (1 + 1/10) * path q t - q :=
    fun q t => rfl
  have h0 : ∀ q, path q 0 = 100 := fun q => rfl
  refine ⟨⟨path 15, h0 15, hpath 15, ?_⟩, ⟨path 10, h0 10, hpath 10, ?_⟩,
    fun B => ⟨path 5, h0 5, hpath 5, ?_⟩⟩
  · have h := payoff_of_above_interest (D := path 15) (r := 1/10) (p := 15)
      (m := 5) (by norm_num) (by norm_num) (hpath 15) (by rw [h0 15]; norm_num)
    exact h
  · intro t
    have h := interest_only (D := path 10) (r := 1/10) (p := 10) (hpath 10)
      (by rw [h0 10]; norm_num) t
    rw [h, h0 10]
  · have h := below_interest_NEGATIVE (D := path 5) (r := 1/10) (p := 5)
      (m := 5) (by norm_num) (by norm_num) (hpath 5)
      (by rw [h0 5]; norm_num) B
    exact h

#print axioms payoff_of_above_interest
#print axioms below_interest_NEGATIVE
#print axioms borrow_witness

end CoreBorrowBeyond
