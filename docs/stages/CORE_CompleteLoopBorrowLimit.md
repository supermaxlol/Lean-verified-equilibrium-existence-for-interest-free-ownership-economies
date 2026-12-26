# A limit on loans, with the core as limit zero

Module: `CompleteLoopBorrowLimit.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

In the core nobody can owe anything: claims are never below zero. Here household `j` may owe up to `b j` claims, and the limit is given from outside. The core is the case `b = 0`.

**What a loan is here.** Who owes, owes claims. At the next date it pays what those claims bring, so the lender shares good and bad years. Claims still add up to capital, and there is no
new price. This is not the bond with a fixed interest of A. Ndiaye, "Debt Overhang versus Liquidity" (arXiv 2612.10055). Only the limit zero, the no-borrowing setting, is common to both. Bonds
in the core are not in this file.

## PROVED

- `shift`: a household that may owe up to `b` is a household of the core that counts its claims from `-b` up, and earns `(1 - r) * b` more at each node.
- `slack_same`: one fixed number of claims above zero, for all dates and histories. Take a vote equilibrium of the core in which no household ever holds fewer than that. Then it is an equilibrium for every limit on loans: the
  same prices, claims and votes. Nobody takes a loan, though it could. Closures are allowed. A decisive group whose voters may borrow gains nothing either.
- `alike_any_limit`: a class of economies in which nobody ever borrows. Households have the same patience and curvature, and each starts with the same part of claims as of labour. There is a vote equilibrium
  with no last date, and it stays one for every limit. It says nothing about economies in which loans are used.
- `eats_at_limit`: a household that owes all it may can eat exactly when what it earns is more than `(r - 1) * b`.
- `room_helps`: at given prices a higher limit makes no household worse off.
- `any_limit_witness`: yearly numbers and real shocks, two households, any limit.

## NEGATIVE

- `at_limit_NEGATIVE`: at given prices, a household that owes the limit and earns no more than `(r - 1) * b` has nothing to eat, whatever it plans. At a return of `21/20` a year that is twenty years of its earnings
  (`limit_in_years`). Whether an equilibrium brings such prices is not claimed.
- `no_work_NEGATIVE`: a household that never works and starts with nothing. Take a history on which returns, multiplied up, pass every bound. Then no limit on loans, however high, lets it eat
  at every date: its debt would have to pass the limit. So a loan does not replace means.
- `no_worker_on_loans_NEGATIVE`: so without shocks no vote equilibrium has such a household and also another one that always holds claims and never eats less than a fixed amount.
- `at_par_it_can`: the condition on returns is needed. At returns of one for ever such a household can live on loans, always owing a little more and never reaching the limit.
- `returns_pass_every_bound`: without shocks and with financing open, the condition holds when one other household holds claims at every date and never eats less than a fixed amount. With real
  shocks it is not checked.

## Limits

- `slack_same` needs that nobody comes near zero. When somebody does want to borrow, `CompleteLoopBorrowForever.small_limit_loop` gives an equilibrium for small limits, in every economy of the core. For limits that are not small, existence is OPEN.
- After a closure the core's line stays: no position in claims goes up beyond what wear leaves. For a debtor this means that it can't pay down faster than wear, and that it may still
  owe more, up to its limit.
- Votes: a household that owes has no votes from claims. Its share counts as zero.
- `room_helps` and `at_limit_NEGATIVE` are at given prices. When prices move, somebody may lose from a higher limit. That is OPEN here.
- That a limit of zero is best is not claimed. Where the limit comes from is not modeled, and neither is law.
