# Payments that are missed, inside the core

Module: `CompleteLoopMissedPayments.lean`. Label: **PARTIAL**, with the limits named below. Author: Shehzad Ahmed.

Old loans fall due at the first date of the core. `CompleteLoopDebtOverhang.too_much_debt` shows that when they are
too large and have to be paid in full, no returns clear. Here a debtor pays what it owes or what it has
pledged, whichever is less. Who bears the rest, and does the loop go on?

## The rule

- `face i j` is what `i` owes `j`. It is a number and carries no rate. The unit is one unit of the first capital at book value,
  which is one good. So a face of `B` here is a debt of `B` goods in `too_much_debt`.
- `g i` is the part of `i`'s claims that is pledged: of its first claims and of the claims it is paid by its own debtors. The rest,
  and all later wages, are out of reach of lenders.
- `Settles`: each debtor pays its face or its pledge, whichever is less, in claims at book value. Its lenders share by the size of
  their loans. Loans may run in a ring.
- Claims are handed over before the first plan. So the settlement needs no buyer, and it works with financing shut at
  the first date too.

## PROVED

- `settles_unique`: when everybody keeps some part (`g i < 1`), there is exactly one settlement, for any network of loans.
  That payments in a network of debts can be cleared is known (L. Eisenberg and T. Noe, "Systemic Risk in Financial
  Systems", Management Science 47, 2001). The proof here is by contraction. What is new is the join with the core.
- `who_bears`: what a debtor misses is above zero exactly when its pledge is worth less than its face. Its lenders bear all of it, each
  by the size of its loan. The shares of the first capital after the settlement add up to one and none is negative, so
  nothing else is lost. Whoever had claims still has some.
- `settled_loop`: after the settlement of loans of **any** size there is a vote equilibrium with no last date.
- `lender_gets`: what a household's claims then bring at the first date. The return there is at least `1 - δ`.
- `handed_over_or_sold`: handing over works with financing shut. A sale does not: at a node where financing is shut, if one
  household gives up `s` more than wear takes, capital carried out is lower by at least `s`. Nobody buys it.
- `missed_witness`: yearly numbers. One loan too large for any returns to clear if it is paid in full. With nine tenths of claims pledged the
  economy goes on. The lender is paid 36% of the first capital and bears more than all of the first capital.

## NEGATIVE

- `full_payment_NEGATIVE`: the same loans with full payment leave no equilibrium.
- `ring_NEGATIVE`: with everything pledged (`g = 1`) two people who own nothing and owe each other 1 settle at every number from 0 to 1.
  So `g i < 1` cannot be dropped in `settles_unique`.
- `passes_on_NEGATIVE`: a household that could pay all it owes if its debtor paid misses a payment, because its debtor misses. A pledge does not
  stop losses from passing on.

## Limits

- The loans fall due at one date, the first, and nobody foresaw a miss when lending. There are no loans at later dates. Misses at
  later dates that lenders foresee are OPEN. So the question who bears missed payments is answered here in part: PARTIAL.
- Claims pass at book value. What they bring can be more or less, since only `1 - δ` is a floor on the first return. To settle at the
  value that claims bring is a fixed point with that return. It is OPEN.
- What is not paid is written off for good. Lenders lose the part that later wages could have paid.
- Nobody chooses to miss, and settling costs nothing. No lender comes before another.
- The pledged part is given. Nobody votes on it.
