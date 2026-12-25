# From debt to ownership: part claims, part wages, part written off

Module: `CompleteLoopDebtToOwnership.lean`. Label: **PARTIAL**, with the limits named below. Author: Shehzad Ahmed.

An economy starts with old loans that may be too large to be paid. The loans are frozen: what is owed at the first date is a
number, and it gathers no more interest. Nobody lends again. Is there a path from there to the core's own loop, and who
loses on the way?

## The path

1. At the first date pledged claims are handed over (`CompleteLoopMissedPayments.Settles`). This is the only date at which claims pass
   for the old loans.
2. For what is still missed, a debtor gives its lenders a part of its wages at each date, up to date `T`. Everybody foresees this. Lenders
   share by the size of their loans. A debtor that misses nothing pays nothing. The payments are income to lenders, who may eat it or
   save it as claims.
3. Straight after a date with financing shut nobody's part of labour income may rise in the core. So payments that end at such a
   date go on until the first date that does not follow a shut one.
4. What is left is written off.

## PROVED

- `path_data`: these incomes are data by node as the core allows (`CompleteLoopVoteTree.NodeData`).
- `path_any`: for loans of any size, any `T` and any parts of wages below one there is a vote equilibrium with no last date on that path. The
  band for capital and the floor and ceiling on the wage bill do not depend on the parts, nor on `T`.
- `path_loop`: so for every `T` there are parts of wages, above zero for every debtor that misses something, with which **nobody ever pays more than
  it owes**, on any history. What is written off is never below zero.
- `OnPath` lists what holds: every use of output is named at every node. What debtors pay at a node is what lenders get
  there. Each debtor with wages pays at least a fixed amount a date. After date `T + k` on every history the payments
  are over, and incomes and rules are the core's own from there on. Here `k` is the longest run of shut dates.
- `loop_from`: from any node after the last payment on, nothing is due, incomes, ballots and the voting rule are the core's own, nobody can do better with another
  plan that starts from the claims it has there, and no decisive group gains from another choice.
- `both_starts`: the same when the institution starts out of order too, with shocks that take no money and raise no cost.
- `path_witness`: yearly numbers and real shocks, with a loan too large for any returns to clear if it is paid in full.

## Who loses

- A debtor loses its pledged claims and a part of its wages until the payments end.
- A lender loses what is written off. For each loan the face is the claims handed over, the wages paid and the part
  written off (`face_split`).
- Prices and votes move for everybody. Nothing is claimed about who gains from that.

## NEGATIVE

- `rate_NEGATIVE`: a statement on the path of one debt. If it gathers interest at the rate `r` and the wages paid stay below the first interest
  by a fixed amount, then the debt passes every bound. So the freeze is needed there. It does not say that every debt with interest grows.
- `all_wages_NEGATIVE`: a debtor with no claims left, whose wages are all taken at the first date and to whom nobody owes anything, has nothing to eat.
  There is no equilibrium. So parts below one are needed.
- `CompleteLoopMissedPayments.full_payment_NEGATIVE`: loans that are large enough can't be paid in full.

## Limits

- The pledged parts and `T` are given. The parts of wages are found here and nobody votes on them. No claim is made that lenders would agree, or that the path is
  the best one for anybody. Lenders get nothing for waiting.
- A part of wages is not a fixed sum. So lenders share the risk of wages, and the amount written off differs by history. It has bounds
  and is not computed.
- While they last, the payments change who gains from the split of the levy, so they can change votes.
- Hours are fixed, so paying out of wages makes nobody work less. With chosen hours it would. That case is OPEN.
- The parts of wages are small enough that nobody can pay too much on any history. So on most histories more could have been paid. A loan that could be paid in
  full over time may still be partly written off here. "Pay until the debt is gone, then stop" is the better rule. It needs what was paid
  before inside the data of a node, and that is OPEN.
- `loop_from` speaks of the rest of the same tree. It does not write that rest as a new economy with its own first date.
- That interest stops is a rule from outside. Law is not modeled.
- The limits of `CompleteLoopMissedPayments` hold: claims pass at book value, and nobody chooses to miss.
