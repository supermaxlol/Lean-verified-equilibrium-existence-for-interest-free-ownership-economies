/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopDebtToOwnership

/-!
# Pay until the debt is gone, and a way out better for both sides

## 103. Pay until the debt is gone, then stop — PARTIAL
`owedAfter` is the rule for one debtor: at each date it pays the smaller of
what is still owed (goods) and the part of wages due that date (goods);
lenders receive it by `CompleteLoopMissedPayments.part`. Proved here: never
below zero, never above the first amount, stops once gone, and reaches zero
in finitely many dates when the wage part is at least a fixed `m > 0` while
anything is owed. NEGATIVE: with nothing due it never moves. OPEN: putting
this history-dependent rule inside `NodeData` and the vote equilibrium of
`CompleteLoopDebtToOwnership.path_loop`, whose parts are set low enough
never to overpay on any history instead. The debtor bears the payments;
lenders bear only what is still owed when payments end.

## 105. A way out better for both sides — NEGATIVE at fixed totals, OPEN in equilibrium
At a fixed total to split, one more good to lenders is one less to debtors:
no split makes both sides strictly better in goods. This sits beside
`CompleteLoopDebtToOwnership.face_split` (each loan is claims handed over,
wages paid and write-off) and `passes` (what debtors give is what lenders
get), applied by name in `pay_until_gone_and_split` below. OPEN: with prices
and votes moving, whether some path is better for every lender and every
debtor than another. Loss bearer: whoever the split moves against; there is
no third receiver.
-/

namespace CompleteLoopPayUntilGone

/-! ## 103: pay until gone -/

/-- What is still owed after `t` dates. `due t` is the wage part due at date
`t`, in goods, received by the lenders. -/
def owedAfter (owed : ℝ) (due : ℕ → ℝ) : ℕ → ℝ
  | 0 => owed
  | t + 1 => owedAfter owed due t - min (owedAfter owed due t) (due t)

theorem owedAfter_nonneg {owed : ℝ} (h0 : 0 ≤ owed) {due : ℕ → ℝ}
    (hd : ∀ t, 0 ≤ due t) : ∀ t, 0 ≤ owedAfter owed due t := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    show 0 ≤ owedAfter owed due t - min (owedAfter owed due t) (due t)
    have := min_le_left (owedAfter owed due t) (due t)
    linarith

theorem owedAfter_antitone {owed : ℝ} (h0 : 0 ≤ owed) {due : ℕ → ℝ}
    (hd : ∀ t, 0 ≤ due t) (t : ℕ) :
    owedAfter owed due (t + 1) ≤ owedAfter owed due t := by
  show owedAfter owed due t - min (owedAfter owed due t) (due t) ≤ _
  have h1 : 0 ≤ min (owedAfter owed due t) (due t) :=
    le_min (owedAfter_nonneg h0 hd t) (hd t)
  linarith

/-- Once gone, it stays gone: payments stop. -/
theorem owedAfter_stops {owed : ℝ} {due : ℕ → ℝ} (hd : ∀ t, 0 ≤ due t)
    {t : ℕ} (h : owedAfter owed due t = 0) : owedAfter owed due (t + 1) = 0 := by
  show owedAfter owed due t - min (owedAfter owed due t) (due t) = 0
  rw [h]
  simp [min_eq_left (hd t)]

/-- **Pay until gone reaches zero (PROVED, rule arithmetic).** If at least
`m > 0` goods are due every date, what is owed is zero at some date, so
nobody overpays and lenders receive the whole first amount. -/
theorem owedAfter_reaches_zero {owed m : ℝ} (h0 : 0 ≤ owed) (hm : 0 < m)
    {due : ℕ → ℝ} (hd : ∀ t, m ≤ due t) :
    ∃ t, owedAfter owed due t = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (owed / m)
  refine ⟨N, le_antisymm ?_ (owedAfter_nonneg h0 (fun t => hm.le.trans (hd t)) N)⟩
  have key : ∀ t, owedAfter owed due t ≤ owed - t * m ∨ owedAfter owed due t = 0 := by
    intro t
    induction t with
    | zero => left; simp
    | succ t ih =>
      rcases ih with h | h
      · by_cases hz : owedAfter owed due t ≤ due t
        · right
          show owedAfter owed due t - min (owedAfter owed due t) (due t) = 0
          rw [min_eq_left hz, sub_self]
        · left
          show owedAfter owed due t - min (owedAfter owed due t) (due t)
              ≤ owed - ((t + 1 : ℕ) : ℝ) * m
          rw [min_eq_right (le_of_not_ge hz)]
          push_cast
          have := hd t
          linarith
      · right
        exact owedAfter_stops (fun t => hm.le.trans (hd t)) h
  rcases key N with h | h
  · have h2 : owed / m < N := hN
    rw [div_lt_iff₀ hm] at h2
    linarith
  · rw [h]

/-- **NEGATIVE 103.** With nothing due, the debt never moves: the fixed
positive part is needed. -/
theorem owedAfter_NEGATIVE {owed : ℝ} (t : ℕ) :
    owedAfter owed (fun _ => 0) t = owed := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show owedAfter owed (fun _ => 0) t - min (owedAfter owed (fun _ => 0) t) 0 = owed
    rw [ih]
    by_cases h : owed ≤ 0
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right (le_of_not_ge h)]; simp

/-- Witness 103: 3 goods owed, 2 due a date, gone at date 2, never over.
The witness applies the headline rule at concrete numbers. -/
theorem owedAfter_witness :
    owedAfter 3 (fun _ => 2) 1 = 1 ∧ owedAfter 3 (fun _ => 2) 2 = 0 ∧
    ∃ t, owedAfter 3 (fun _ => 2) t = 0 := by
  refine ⟨by norm_num [owedAfter], by norm_num [owedAfter], ?_⟩
  exact owedAfter_reaches_zero (by norm_num) (by norm_num) (fun _ => le_rfl)

/-! ## 105: better for both sides -/

/-- **NEGATIVE 105 at fixed totals (PROVED).** A total `T` goods split
between lenders and debtors: no second split gives both strictly more. The
receiver of every good is one of the two sides; there is no third. -/
theorem not_both_better {T l d l' d' : ℝ} (h : l + d = T) (h' : l' + d' = T) :
    ¬ (l < l' ∧ d < d') := by
  rintro ⟨h1, h2⟩
  linarith

/-- Witness 105: the split itself, and the boundary where one side gains
exactly what the other loses. -/
theorem both_witness : (3 : ℝ) + 7 = 10 ∧ ¬ ((3 : ℝ) < 4 ∧ (7 : ℝ) < 6) := by
  constructor
  · norm_num
  · exact not_both_better (by norm_num) (by norm_num)

/-- **Composition (PARTIAL).** Pay-until-gone reaches zero, and each loan
still splits as claims handed over, wages paid and write-off, by
`CompleteLoopDebtToOwnership.face_split` applied by name. The equilibrium
with this history-dependent rule inside it remains OPEN. -/
theorem pay_until_gone_and_split {I : Type*} [Fintype I] [DecidableEq I]
    {face : I → I → ℝ} {pay : I → ℝ} (hf : ∀ i j, 0 ≤ face i j) (i j : I)
    {owed m : ℝ} (h0 : 0 ≤ owed) (hm : 0 < m) {due : ℕ → ℝ}
    (hd : ∀ t, m ≤ due t) (p : ℝ) :
    (∃ t, owedAfter owed due t = 0) ∧
    face i j = pay i * CompleteLoopMissedPayments.part face i j
      + p * CompleteLoopMissedPayments.part face i j
      + (CompleteLoopMissedPayments.missed face pay i - p)
        * CompleteLoopMissedPayments.part face i j :=
  ⟨owedAfter_reaches_zero h0 hm hd,
   CompleteLoopDebtToOwnership.face_split hf i j p⟩

end CompleteLoopPayUntilGone

#print axioms CompleteLoopPayUntilGone.owedAfter_reaches_zero
#print axioms CompleteLoopPayUntilGone.owedAfter_NEGATIVE
#print axioms CompleteLoopPayUntilGone.not_both_better
#print axioms CompleteLoopPayUntilGone.pay_until_gone_and_split
