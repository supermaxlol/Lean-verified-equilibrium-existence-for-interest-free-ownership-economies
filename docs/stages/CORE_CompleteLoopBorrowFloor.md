# Capital keeps a floor when households may owe a little

Module: `CompleteLoopBorrowFloor.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

In the core all claims are capital, and that keeps capital above a floor. When households may owe, all
claims are capital and debts. This file shows that the floor holds all the same when the limits on
loans are small beside it.

## The argument

- After an open node the goods that others owe are added to what one household can eat. With small
  limits this at most doubles it. An economy with less patience (`half`) has room for that, so the
  core's edges are used and the floor doesn't depend on the limits.
- At a shut node the argument runs on the households that hold claims. Who brings in a debt can't bring
  capital back. The others keep at least what is left of all capital after wear, and all debts are taken off
  that. So the floor has to fall a little faster than capital wears.

## PROVED

- `loan_step`: the floor at one node, for any numbers.
- `loan_range`: the band for capital on every finite tree, for any economy whose numbers meet the bounds
  of `CompleteLoopNodeRange` and limits that meet `SmallLims`.
- `want_half`: with patience cut by `2 ^ σ` a household wants twice as much.

## What is assumed about the limits

- `Lims`: a limit is never negative, and **while financing is shut it wears down as capital does**. This is
  a rule about loans, not a result.
- `SmallLims`: all loans together are at most half the least capital and half of the goods it makes, the
  floor leaves room for them at a shut node, and after a shut node nobody may owe more than its labour can carry.

## Limits

- The tree is finite, but no constant depends on its length.
- That small enough limits meet `SmallLims` is shown in `CompleteLoopBorrowTree`.
