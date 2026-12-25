/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopDebtToOwnership

/-!
# A bank on the path from today's debt to ownership: what is model, what is law

Item 92. Reuse, exact: `CompleteLoopDebtToOwnership.path_loop` and `path_any`
(a vote equilibrium with no last date on the wage-part path, for loans of any
size, parts of wages below one, nobody paying more than owed),
`CompleteLoopMissedPayments.settled_loop` (settlement of any size, then the
loop), `CompleteLoopDebtToOwnership.rate_NEGATIVE` (debt gathering interest
with payments below the first interest by a fixed amount passes every bound;
applied by name below), and `CoreAtTheEdges.fixed_promise` (a bank beside the
economy at one node: a fixed promise above what claims return in some state
is short in that state; not imported here, not re-proved).

## Blocked, outside Lean, exact

No theorem in this programme proves, and none here claims, any of: that
interest is frozen by law and the freeze is enforced; that a bank is
chartered, licensed or supervised; deposit insurance or a lender of last
resort; courts, priority among lenders, or seizure of pledged claims;
that depositors or lenders agree to the path. Those are legal and
institutional givens. The model below assumes collections happen as stated
and asks only what a bank standing between debtors and lenders can promise.

## The model remainder attempted

A bank on the path collects `coll t` from debtors at each date (the wage
parts of `path_loop`, in goods) and promises depositors `prom t`, holding a
reserve `R t` with `R (t+1) = R t + coll t - prom t`.

- `reserve_eq` (**PROVED**): the reserve is the starting reserve plus all
  collections less all promises, exactly.
- `solvent_of_covered` (**PROVED**): if each date's promise is covered by
  that date's reserve and collections, the reserve never goes below zero.
- `short_of_overpromised` (**PROVED**): if total promises to a date exceed
  the starting reserve plus total collections, the reserve at that date is
  below zero. A bank cannot promise more than the path collects plus what it
  starts with, however the law describes it.
- `interest_bank_NEGATIVE` (**PROVED**, applying
  `CompleteLoopDebtToOwnership.rate_NEGATIVE` by name): if what the bank is
  owed gathers interest and collections stay below the first interest by a
  fixed amount, the amount owed passes every bound. The freeze is load
  bearing in the model, which is why its legal enforcement above is blocked,
  not proved.
- `bank_witness` (**PROVED**): numbers for covered and overpromised.

## NEGATIVE

- `overpromise_NEGATIVE` (**PROVED**): dropping the cover condition at the
  first date already makes the reserve negative. Cover cannot be dropped.

## Limits

- **PARTIAL / OPEN**: a bank inside the core's vote equilibrium, choosing
  promises that households foresee, lending again during the path, and
  default by the bank itself, are not built here. Collections are taken as
  the path gives them; that the path exists is `path_loop`, reused, not
  re-proved. Who bears a bank shortfall inside the loop stays open, as does
  every legal item listed above.
-/

namespace CoreBankPath

open Finset

variable {R coll prom : ℕ → ℝ}

/-- The reserve, exactly: start plus collections less promises. -/
theorem reserve_eq (hR : ∀ t, R (t + 1) = R t + coll t - prom t) (T : ℕ) :
    R T = R 0 + ∑ t ∈ Finset.range T, coll t - ∑ t ∈ Finset.range T, prom t := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [hR T, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- **Covered promises keep the bank solvent (PROVED).** -/
theorem solvent_of_covered (hR : ∀ t, R (t + 1) = R t + coll t - prom t)
    (h0 : 0 ≤ R 0) (hcov : ∀ t, prom t ≤ R t + coll t) :
    ∀ t, 0 ≤ R t := by
  intro t
  induction t with
  | zero => exact h0
  | succ t _ =>
    rw [hR t]
    linarith [hcov t]

/-- **Overpromising is short, exactly (PROVED).** Total promises beyond the
starting reserve plus total collections put the reserve below zero. -/
theorem short_of_overpromised (hR : ∀ t, R (t + 1) = R t + coll t - prom t)
    {T : ℕ} (h : R 0 + ∑ t ∈ Finset.range T, coll t
      < ∑ t ∈ Finset.range T, prom t) :
    R T < 0 := by
  rw [reserve_eq hR T]
  linarith

/-- **NEGATIVE: cover dropped at the first date.** A first promise above the
starting reserve plus first collections already makes the reserve negative. -/
theorem overpromise_NEGATIVE (hR : ∀ t, R (t + 1) = R t + coll t - prom t)
    (h : R 0 + coll 0 < prom 0) :
    R 1 < 0 := by
  have := short_of_overpromised hR (T := 1) (by simpa using h)
  exact this

/-- **NEGATIVE: interest on what the bank is owed (PROVED by
`CompleteLoopDebtToOwnership.rate_NEGATIVE`).** If the amount owed gathers
interest at rate `r` and collections stay below the first interest by a
fixed amount `m > 0`, the amount owed passes every bound. -/
theorem interest_bank_NEGATIVE {D coll : ℕ → ℝ} {r m : ℝ}
    (hr : 0 ≤ r) (hm : 0 < m)
    (hD : ∀ t, D (t + 1) = (1 + r) * D t - coll t)
    (hcoll : ∀ t, coll t ≤ r * D 0 - m) (B : ℝ) :
    ∃ t, B < D t :=
  CompleteLoopDebtToOwnership.rate_NEGATIVE hr hm hD hcoll B

/-- **Witness (PROVED).** Reserve `10`, collections `5` a date: promising `5`
keeps the reserve at `10` for good; promising `20` at the first date is
short. -/
theorem bank_witness :
    (∀ t, (fun _ => (10 : ℝ)) t = 10) ∧
    ∃ R coll prom : ℕ → ℝ,
      (∀ t, R (t + 1) = R t + coll t - prom t) ∧ R 0 = 10 ∧
      (∀ t, coll t = 5) ∧ (∀ t, prom t = 5) ∧ ∀ t, 0 ≤ R t ∧
    ∃ R coll prom : ℕ → ℝ,
      (∀ t, R (t + 1) = R t + coll t - prom t) ∧ R 0 = 10 ∧
      coll 0 = 5 ∧ prom 0 = 20 ∧ R 1 < 0 := by
  refine ⟨fun t => rfl, fun _ => 10, fun _ => 5, fun _ => 5,
    fun t => by norm_num, rfl, fun t => rfl, fun t => rfl, fun t => by norm_num,
    fun t => 10 - 15 * t, fun _ => 5, fun _ => 20,
    fun t => by push_cast; ring, by norm_num, rfl, rfl, by norm_num⟩

#print axioms reserve_eq
#print axioms short_of_overpromised
#print axioms interest_bank_NEGATIVE
#print axioms bank_witness

end CoreBankPath
