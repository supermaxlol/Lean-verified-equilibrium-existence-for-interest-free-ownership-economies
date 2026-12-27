# Loans with a fixed interest, beside the core

Module: `CompleteLoopFixedLoan.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

The core has no loan with a fixed interest. This file is a comparison. It asks what such a loan would
do in the core, and what it would cost. It must be kept apart from a loan in claims
(`CompleteLoopBorrowForever`), where the lender shares good and bad years.

## The loan

- At a node one can lend or borrow at the price `q n`. One unit pays one good at the next date, the same at
  every shock. The interest is `1 / q n - 1`.
- **The limit** `s j n` is on the goods borrowed now. What is due at the next date is then at most `s j n / q n`.
- **The market clears** when loans add up to zero at every node. Claims add up to capital, as in the core. So
  goods add up as in the core, with no new term (`goods_same`).
- **Default** is that what is due is more than a household can pay. There is none here, because loans have to be
  safe (`Safe`): the most that `j` can owe is at most its pay for work at every next node. Then every plan
  within the limits can be paid, at every shock, with financing shut and without a new loan (`safe_pays`).
- While financing is shut no loan is made. An old one is due and is paid.
- **Votes** go with claims held. A loan gives no vote. Voters compare plans that may lend and owe.

## PROVED

- `price_supports`: take a vote equilibrium of the core in the band, with real shocks and closures, and safe
  limits. Let the price be at least what a safe unit is worth to each household, and just that for who may
  owe. Then it is an equilibrium with fixed loans, votes included, and nobody lends.
- `priced_core`: so every equilibrium of the core in the band has a fixed interest at which nobody wants to lend,
  when nobody may owe. It is set by the household that values a safe unit most. The core tells it
  without having the loan.
- `alike_no_loans`: households in proportion, with the same patience and curvature. A safe unit is worth the same
  to all. So at one interest nobody lends or owes, for all limits at which loans are safe.
- `claims_to_fixed`: when the return of the next date is known one date ahead and financing is open, a fixed loan
  at that return is the loan in claims. Meals, goods and the sums borrowed are the same.
- `fixed_small_loop`: so for every economy of the core without shocks, and small limits, there are best plans
  with fixed loans and cleared markets, with no last date. The decisions are those voted when loans are in claims.
- `quiet_votes`: where no ballot moves anybody's income, such an allocation is a vote equilibrium for every rule.
- `zero_is_core_fixed`: with the limit zero it is the core.
- `loan_bound`: the step behind it. It says how much a rival plan with loans can be ahead at a given depth.
- `fixed_witness`: yearly numbers. A worker owes at every date at an interest of `1/24`, in a vote equilibrium.
- `no_loans_witness`: yearly numbers with real shocks and closures. Everybody may owe and nobody does.

## NEGATIVE

- `default_NEGATIVE`: drop only that loans are safe. A household that owes all it may can come to a shock at which
  it can't pay, whatever it plans. `default_example` has numbers.
- `differ_NEGATIVE`: with returns that differ between two shocks, no fixed payment is a loan in claims.
- `stakes_differ_NEGATIVE`: with a loan in claims a change in the return reaches lender and debtor. With a fixed
  loan it reaches only who holds the claims. So a household can gain from a ballot with one loan and lose from the
  same ballot with the other. This is why `fixed_small_loop` says nothing about votes. It is about given numbers,
  not about an equilibrium in which the outcome of a vote differs.

## Limits

- Equilibria with real shocks and with ballots that matter are in `CompleteLoopFixedForever`, for small limits. That somebody
  does owe in them is in `CompleteLoopFixedUsed`, when patience differs. For limits that are not small, existence is **OPEN**.
- In `priced_core` nobody may owe. When some may owe and value a safe unit less than others, there would be trade.
  `CompleteLoopFixedUsed` has that case.
- The interest can be below zero. That a price `q` is at most one is not shown in `priced_core`, `alike_no_loans` or
  `fixed_small_loop`. In `fixed_witness` it is `24/25`.
- In `fixed_witness` the votes hold because no ballot moves anything.
- Loans that can be missed, with a price that foresees it, are not here.
- The limits are given. The band is asked of the equilibrium, as in `CompleteLoopBorrowZero`.
- Not claimed: that a fixed interest is allowed or good, or that it is better or worse than sharing.
