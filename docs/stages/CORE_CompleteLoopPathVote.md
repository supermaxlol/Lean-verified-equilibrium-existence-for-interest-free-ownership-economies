# A vote on the way out of debt

Module: `CompleteLoopPathVote.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopDebtToOwnership.path_loop` gives a path from old loans to ownership for any pledged parts of claims and any last date of payment. Which path
is taken was given there. Here people vote on it, once, before the first date.

## PROVED

- `path_votes`: take a finite list of `p` paths. They differ in the claims that are pledged and in the date up to which wages are paid. Each
  household counts what its whole endless future is worth on each path, with the prices that path brings. Every such worth is a finite number. With a quota of at
  least `1 - 1 / p`, some path is beaten by no other. For two paths one half is enough.
- `path_votes_exist`: every path on the list has an outcome, so the vote is about something.
- `new_start`: take any node after the last payment and any shock that comes next. The economy that starts there with its own first date, from the capital, the capacity and the claims
  that the path left, is an economy of the core, and it has a vote equilibrium with no last date. So the path does reach a start from which the core's loop goes on for ever.
- `path_vote_witness`: yearly numbers and real shocks. A worker owes more than the whole first capital. The choice is between payments up to date 10 and up to date 30.

## NEGATIVE

- `one_lender_NEGATIVE`: when votes go by claims and one lender holds more than the quota, that lender alone decides. A path that gives it more beats one that is better for
  everybody else. So a path that stands need not be good for debtors.
- `CompleteLoopMissedPayments.full_payment_NEGATIVE`: to pay loans that are large enough in full is not a path at all, so it can't be on the list.

## Limits

- The list is given, and so is the way to pick the parts of wages on each path.
- Votes are counted at the shares before claims are handed over. The vote is held once and the path is kept.
- To stand is not to be agreed on by all. Whether some path is better for every lender and every debtor than some other is OPEN.
- `new_start` gives an equilibrium of the new economy. That it is the one that the path itself goes on with is not claimed: there may be more than one.
- The limits of `CompleteLoopDebtToOwnership` and `CompleteLoopRulePath` hold.
