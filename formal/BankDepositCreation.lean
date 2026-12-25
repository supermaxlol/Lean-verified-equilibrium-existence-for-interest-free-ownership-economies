/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import MoneyBankingSettlement

/-!
# Bank deposit creation under a reserve requirement (item 59 remainder)

The landed base already has money price return and settlement
(`MoneyBankingSettlement`, Stage 1730: `money_price_return`,
`settlement_waterfall_total`), the banking re-entry negative
(`BankingReentryNegative`, Stage 1762: netting does not create
settlement value, an escrow entry is not cash), ownership-based
intermediation (`OwnershipBasedFinancialIntermediation`, Stage 1385)
and the intermediation stack (Stage 311). Stage 1730 states the
residual plainly: banking intermediation (deposit creation, reserve
choice, lender-of-last-resort) has no base module.

This file adds the deposit-creation leg only, as balance-sheet
accounting with a reserve requirement. It does not join the joint
tuple, and no banking equilibrium is claimed.

**Headline.** `deposit_creation_bound`: a bank whose balance sheet
balances (`loans + reserves = deposits + equity`), holding reserves
at most `R`, with reserve requirement `r * deposits ≤ reserves` at
`0 < r`, has `deposits ≤ R / r`. Deposit creation is bounded by
reserves over the requirement ratio, whatever the loan book.
`deposits_eq`: deposits are exactly loans plus reserves minus equity,
so a loan expansion with reserves and equity fixed creates deposits
one-for-one (`loan_creates_deposit`).

**NEGATIVE.** `no_requirement_unbounded_NEGATIVE`: at `r = 0` the
bound fails outright — for every stated deposit total there is a
balanced balance sheet with zero reserves meeting the (empty)
requirement. The positive requirement is load-bearing.

**Non-vacuity.** `witness_concrete`: loans 90, reserves 10, deposits
100, equity 0 at `r = 1 / 10` balances, meets the requirement with
equality, and attains the bound `100 = 10 / (1 / 10)`.

**Supplied vs derived.** The balance-sheet fields, the requirement
ratio `r` and the reserve cap `R` are supplied institutional
parameters; no equation here derives `r` from voting, welfare or
equilibrium, and reserve choice and lender-of-last-resort remain
open. Whether any contract so formalised is Shariah-compliant is a
non-Lean gate; no compliance claim is made.

**Reuse audit.** Imported and applied in-proof:
`MoneyBankingSettlement.settlement_waterfall_total` (Stage 1730),
composed as `settlement_leg_reused` below and stated separately, not
identified with deposits. Overlap: deposit creation itself is in no
landed module (Stage 1730 names it as the residual); the balance-sheet
identity and reserve bound are the new remainder only. Nothing landed
is reproved.

**Status: PARTIAL.** Accounting leg exact as stated; identification
with the joint tuple, endogenous reserve choice and any equilibrium
selection are not claimed.
-/

namespace BankDepositCreation

/-- A bank balance sheet: loans and reserves on the asset side,
deposits and equity on the liability side. -/
structure Bank where
  loans : ℝ
  reserves : ℝ
  deposits : ℝ
  equity : ℝ
  balance : loans + reserves = deposits + equity

/-- Deposits are exactly loans plus reserves minus equity. -/
theorem deposits_eq (b : Bank) :
    b.deposits = b.loans + b.reserves - b.equity := by
  have h := b.balance
  linarith

/-- With reserves and equity fixed, expanding loans by `d` expands
deposits by exactly `d`: lending creates deposits one-for-one. -/
theorem loan_creates_deposit (b : Bank) (d : ℝ) :
    (b.loans + d) + b.reserves - b.equity = b.deposits + d := by
  rw [deposits_eq b]
  ring

/-- Deposit creation bound: under a positive reserve requirement
`r * deposits ≤ reserves` and a reserve cap `reserves ≤ R`, deposits
are at most `R / r`, whatever the loan book. -/
theorem deposit_creation_bound (b : Bank) (r R : ℝ)
    (hr : 0 < r) (hreq : r * b.deposits ≤ b.reserves)
    (hcap : b.reserves ≤ R) :
    b.deposits ≤ R / r := by
  rw [le_div_iff₀ hr]
  linarith [mul_comm r b.deposits ▸ hreq]

/-- NEGATIVE: at `r = 0` there is no bound. For every stated deposit
total `D` a balanced balance sheet with zero reserves meets the empty
requirement `0 * deposits ≤ reserves`. -/
theorem no_requirement_unbounded_NEGATIVE (D : ℝ) :
    ∃ b : Bank, b.deposits = D ∧ b.reserves = 0 ∧
      (0 : ℝ) * b.deposits ≤ b.reserves := by
  refine ⟨⟨D, 0, D, 0, by ring⟩, rfl, rfl, by simp⟩

/-- Non-vacuity witness: loans 90, reserves 10, deposits 100, equity 0
at requirement ratio `1 / 10` attains the bound with equality. -/
theorem witness_concrete :
    ∃ b : Bank, b.deposits = 100 ∧
      (1 / 10 : ℝ) * b.deposits ≤ b.reserves ∧
      b.deposits ≤ 10 / (1 / 10 : ℝ) := by
  refine ⟨⟨90, 10, 100, 0, by norm_num⟩, rfl, by norm_num, by norm_num⟩

/-- Reused settlement leg, stated separately and not identified with
the deposit stock: the waterfall pays exactly `min Pool cs.sum`
(`MoneyBankingSettlement.settlement_waterfall_total`, Stage 1730,
applied here, not reproved). -/
theorem settlement_leg_reused (Pool : ℕ) (cs : List ℕ) :
    (FinancingClaims.waterfall Pool cs).sum = min Pool cs.sum :=
  MoneyBankingSettlement.settlement_waterfall_total Pool cs

end BankDepositCreation
