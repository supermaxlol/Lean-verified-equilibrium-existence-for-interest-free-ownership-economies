# Small loans in the core, and somebody uses them

Module: `CompleteLoopBorrowSmall.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopBorrowForever.small_limit_loop` finds an equilibrium with loans for every economy of
the core and all small limits. This file says that it is about the same loans as
`CompleteLoopBorrowLimit`, and that such limits are used.

## PROVED

- `open_same`: with financing open everywhere and a limit `b j` that is the same at every node, the
  equilibrium of `CompleteLoopBorrowForever` is the one of `CompleteLoopBorrowLimit`.
- `fixed_limit_loop`: so for every economy of the core, with shocks and votes and no last date, there
  is an equilibrium with a small fixed limit. One `ε > 0` serves all of them with the same data, whatever
  the finite set of shocks.
- `small_limits_used`: one yearly economy. For every `ε > 0` there are limits within `ε` and a vote
  equilibrium with no last date in which a worker owes at every date. So also at limits that
  `small_limit_loop` allows, somebody can really owe.

## NEGATIVE

- `large_limit_NEGATIVE`: the step that fails when a limit is large. Who comes to a node with a debt
  at the limit, and earns less than what that debt brings its lenders, can't eat. The proof of
  `small_limit_loop` needs that everybody can eat from any debt within the limit.

## Limits

- The numbers of `small_limits_used` are yearly: the return is about 4% a year and capital wears by
  8%. The debt is small: it is at most a small part of a year's wages, as small as `ε` asks.
  `CompleteLoopLoansUsed.loans_witness` has a debt of `6/25` of a year's wages. That is not shown to
  be within the `ε` of `small_limit_loop`, since `ε` is proved to exist and not computed.
- The equilibrium of `small_limits_used` is the closed form of `CompleteLoopLoansUsed`, with its own
  least capacity. It is not said to be the one that `small_limit_loop` finds.
- There are no shocks in `small_limits_used`, and the split of the levy is fixed.
- Whether an economy of the core has an equilibrium for every limit, also a large one, is **OPEN**.
  The step above fails, but that doesn't show that there is none. In `CompleteLoopLoansUsed` there is
  one for every limit that is high enough.
