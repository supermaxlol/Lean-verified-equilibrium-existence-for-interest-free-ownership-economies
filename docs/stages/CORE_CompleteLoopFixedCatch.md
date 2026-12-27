# Best plans with claims and loans, with no last date

Module: `CompleteLoopFixedCatch.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

This is a step for a comparison. The core has no loan with a fixed interest. A household holds claims and
loans with a fixed payment (`CompleteLoopFixedHouse`). Trees are cut at later and later last dates.

## PROVED

- `catch_loans`: take a best plan on every cut, with a dislike of loans that goes to zero, and let plans, returns,
  pay and prices of loans converge node by node. Then the limit is a best plan of claims and loans with no last
  date and no dislike. As `CompleteLoopTreeCatch.catch_limit`, with loans.
- `rival_bound`: how far a rival plan with loans can be ahead of a best one at a given depth, when pay may differ
  at some nodes. It is at most what the change in pay is worth, and what the best plan still has to come.

## The safe plan

A rival is followed to a date `N`. Then it is left for a small part of a safe plan, which holds claims only. What the rival
owes at `N` is paid from pay. This needs that the limit on what is due is at most the pay at every next node.

## Limits

- Curvature is above one, and financing is open or shut at each node.
