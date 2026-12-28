# An equal grant of which a part can't be sold

Module: `CompleteLoopLock.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopGrant` shows that a grant which may be sold gives ownership no floor: the less patient eat it.
It also says what a lock would give along one path, with no equilibrium. Here the lock is in the equilibrium.

**The rule.** Out of the grant of each date with open financing every household has to keep claims worth `g`
for good. The rest of the grant it may sell. What is locked wears down as capital does. While financing is
shut nothing is added. So the lock follows `lock' = (1 - δ) lock + g` or `lock' = (1 - δ) lock`, from zero at
the start. It depends on when financing was open and on nothing else. No vote moves it, and everybody
foresees it.

Everything else is the core with the grant. Locked claims earn what every claim earns, are part of capital
and count in votes. A household may hold more than the lock and never less (`held_limits`). In the terms of the
files on small loans this is a limit below zero, so their definitions of plans and votes are used as
they stand.

## PROVED

- `lock_eq`, `lock_mem`, `lock_ge`, `lock_open`, `lock_is_locked`: the law of the lock, its bounds, and that with
  financing always open it is `CompleteLoopGrant.locked` with a lock that never ends.
- `lock_loop`: a vote equilibrium with no last date and the lock foreseen, for any finite set of shocks.
  The floor under capital is what is locked.
- `lock_fits`: every small enough `g` fits every economy of the core in which everybody has pay. Pay at the
  floor falls more slowly than the floor, also where the floor under compute falls with it.
- `locked_grant`: the two together for the economy with an equal grant, from primitives. A household may have
  neither work nor claims at the start.
- `grant_covers`: at every node a household's grant, after its part of the levy, is at least twice `g`. So the lock is paid
  by the grant and is never an order to buy with wages.
- `owns_for_good`, `owns_open`: everybody's part of all claims has a floor, `(1-δ)^i g / M` when `i` closures
  came in a row, and `(g / δ) / M` in the long run where financing never closes.
- `lock_witness`: one yearly economy, twice. With the whole grant free to sell the household that
  never works holds nothing at dates that never stop coming. With a small part locked nobody ever falls below a
  floor again. These are two equilibria that exist, one for each rule.

## NEGATIVE

- `lock_no_gain`, `lock_costs`: at given returns and incomes the lock never makes a household better off. It is a loss, by one
  amount above zero, for a household that would hold less somewhere.
- `back_to_lock`: in a certain future with financing always open, a household less patient than another of the
  same curvature comes back to exactly what is locked, at dates that never stop coming. The lock sets what it
  owns. Its own saving doesn't.

## Limits

- Given an equilibrium, the floor on ownership is the lock itself divided by the most that capital can be. What is new is
  that an equilibrium with votes and no last date has the lock in it.
- `g` is given and small. `lock_fits` gives a bound for it and not the largest one. In the
  example the lock is about one part in eighty of a household's first grant (`g` is 1/256, and by hand the
  grant is about 0.31 at the start), and the floor it gives is one part in 100,000 of all claims. The floor goes to zero with `g`.
- A lock on the whole grant is **OPEN**. The lock would then move with output and so with votes.
- Everybody's lock is the same. Nobody is born and nobody dies.
- Financing has to be open at the first date. Else nothing is locked until it opens.
- Nobody may borrow against locked claims. With small loans people could undo a part of the lock: **OPEN**.
- `lock_costs` holds returns fixed. Whether people are better off once returns have moved is **OPEN**.
- `back_to_lock` needs a certain future. `CompleteLoopRiskRunsOut.back_to_lock_risk` has it with real risk.
- The grant is a given part of output, and nobody votes on it or on the lock.
- The example keeps `topUp`, the part of claims' earnings that may pay for compute, at zero. The theorems hold for any value
  that the core allows.
