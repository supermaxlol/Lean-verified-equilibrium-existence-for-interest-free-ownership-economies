# Debts that are too large, and the same start as ownership

Module: `CompleteLoopDebtOverhang.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

The core starts with claims on capital and no debts. Here households also owe each other at
the first date: household `j` is owed `owed j` in goods, or owes it when the number is
negative. The question is whether any returns clear the market.

The idea that inherited debt can leave no equilibrium is Proposition 3 of A. Ndiaye, "Debt
Overhang versus Liquidity", arXiv 2612.10055, for an economy without production, in
continuous time, with a last date. The statement and the proof here are for the core:
production, capital, shocks, and no last date.

## What lenders can hold

Loans at any rate, and capital. Capital returns at least what does not wear out, `1 - δ`. So a
saver gets at least `1 - δ` at every node. The proof uses nothing else about returns.

## PROVED

- `spends`: at such returns, a household with a best plan uses at least the part `1 - thrift`
  of all it has at the first date. Here `thrift = (β (1 - δ) ^ (1 - σ)) ^ (1 / σ)`, and
  `thrift < 1` is the core's own condition for owners who never work. Shocks, wages and
  closures are allowed.
- `too_much_debt`: if the lenders' parts `1 - thrift` of what they are owed add up to more than output and the capital that is left
  at the first date, no returns, incomes and plans clear the goods of the first date, as long as the
  loans are paid in full.
- `as_ownership`: the same people, technology and first capital, with the first capital
  owned in any shares, have a vote equilibrium with no last date.
- `lender_loses`: what a lender then gets at the first date, for any share. If this lender alone was
  owed too much, it is less than the part `1 - thrift` of the loan. So
  ownership works because lenders are not paid in full.
- `overhang_witness`: the yearly economy with one worker and three owners has such debts.

## NEGATIVE

- `small_debts_clear`: loans as such do not fail. When each debtor's first claims cover what it
  owes, the economy with loans clears at the returns of the core with the shares moved.

## Limits

- **The sizes are very large.** `too_much_debt` gives a size that is enough, and it is not the exact
  limit. At yearly numbers (`β = 0.94`, `δ = 0.08`, `σ = 3/2`) `1 - thrift` is about 0.013. So
  the debts have to be some hundreds of years of output. Nothing here is about debts of the usual
  size. The exact limit is what debtors can ever pay out of later income. It is OPEN.
- Loans are paid in full or the economy does not clear. Default is not modeled.
- Lenders do not borrow themselves. What debtors do is left free, which only makes the
  statement stronger.
- With `σ > 1` the floor on returns is needed: if lenders could hold nothing but loans, a low enough
  rate would make them spend little.
