# An equilibrium in which somebody borrows

Module: `CompleteLoopLoansUsed.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopBorrowLimit` puts a limit on loans into the core and shows economies in which nobody uses it. Here somebody does. Some households earn a smaller part of all wages at the first date than
later on. Who holds few claims borrows then, and pays what those claims bring at every date after.

A loan is as in `CompleteLoopBorrowLimit`: who owes, owes claims, and the lender gets what those claims bring. Without shocks that is a loan at the return on capital.

## The economy

No shocks, financing open, a steady levy with one split, compute that is plentiful and does not wear out, and a first capital at which the return is what patience asks: `β R = 1` for everybody. All wages are `w` at
every date. Household `j` earns the part `f j` of them at the first date, and the part `ℓ j` from then on. Curvature may differ in any way.

## PROVED

- `loans_used`: a vote equilibrium with no last date for every limit that is high enough, in closed form. Household `j` holds `x₀ j * K - (ℓ j - f j) * β * w` claims from the first date on, and eats the same at every date. Capital,
  capacity and output do not move.
- `who_borrows`: household `j` owes, at every date, exactly when what it lacks at the first date, in present value, is more than its first claims. So the limit is used by some households and not by others.
- `loan_helps`: a household that would owe `d` more than its limit allows is worse off for it. At the same prices each plan within the lower limit is worth less by a fixed amount.
- `loans_witness`: yearly numbers. A worker with no claims earns a quarter of all wages in the first year and half of them after. It borrows `6/25` of a year's wages of the whole economy and never pays the loan back, only what
  it brings. A limit of a quarter of those wages is enough.

## NEGATIVE

- `limit_zero_NEGATIVE`: with the limit of the core, zero, the allocation of the witness is not an equilibrium. So loans are really used there.

## Limits

- This is one class of economies with a closed form. For small limits, `CompleteLoopBorrowForever.small_limit_loop` gives an equilibrium in every economy of the core. For limits that are not small that is OPEN.
- `loan_helps` is at given prices. With the lower limit other prices would clear the market, and then somebody else may gain or lose.
- The debt is never paid down. It is not a debt that grows: what is owed is the same at every date.
- There are no shocks here, so nothing is said about loans that go wrong.
- The split of the levy is fixed. With a ballot on the split, those who owe and those who hold claims want different splits.
