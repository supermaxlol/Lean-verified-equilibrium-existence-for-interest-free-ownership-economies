# Compute paid for from more than its own rent

Module: `CoreInvestMore.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

In the core new compute is paid from the rent that compute earns, and from nothing else. So where compute is plentiful today nothing can be built,
even when next year needs more. `topUp` in `VData` loosens this: a part `φ` of what claims earn from output, counted as if they bore the whole levy,
may be added to the rent. It is below one, and zero unless an economy says otherwise. This file says what that changes.

The owners pay for what is built, each by its claims, out of what claims pay in that year. A household without claims pays nothing now.

## PROVED

- `room_loop`: for every economy of the core and every `φ` below one there is an equilibrium with votes and no last date.
- `old_cap_test`, exact: an equilibrium in which the rent alone pays stays one with the part `φ`, prices, claims, capital, compute and the split
  unchanged, **if and only if** at no node a group that decides gains, all of it, from some amount above the rent, within the new limit and
  within what the next date needs. So where the rent covers what the next date needs, the old limit held nobody back.

## NEGATIVE

- `rent_only_NEGATIVE`: the old limit can hold a majority back. Yearly technology, a first capital of one, one owner, three workers who start with
  nothing, one vote each. At the first date compute earns nothing. With `φ` one half there is an equilibrium, and every equilibrium invests there.
  With the rent alone nothing is invested, and none of its equilibria is one of the wider economy.
- `no_limit_NEGATIVE`: with no limit at all there may be **no** equilibrium. Two dates, the same people and technology, little compute at the start and
  dear to build. Workers pay nothing now and earn more next year, so they vote for nearly all that next year can use. The owner can then only live if next
  year's capital is tiny, and in so poor a year everybody would rather have saved. With any `φ` below one the same economy has an equilibrium.

So some limit on what a majority may charge to the owners is needed for the theorem. It need not be the rent.

## Limits

- `φ` is given from outside, one number for the economy. How it is chosen is **OPEN**.
- `φ` equal to one, and a limit that also counts old capital, are **OPEN**. The floor under capital in `room_loop` goes to zero as `φ` goes to one, by
  this proof.
- `no_limit_NEGATIVE` has two dates and no risk, and one vote each. With no last date, or when only claims vote, it is **OPEN**. `FreeEq` is `VoteEq` with
  the share of investment read as an amount. It is a definition of this file, used only for that result.
- In `rent_only_NEGATIVE` the levy is certain and financing never closes. The floor on compute is at most `4/25`, so that keeping it costs nothing at the first date.
- `old_cap_test` keeps everything but the ballot as it was. It does not say where the economy goes when the test fails.
- `old_cap_test` takes two facts as given: the links at every node (`NodeLinks`), and that the floor on compute fits under the old top. The equilibria of the
  existence theorem have both.
- In `no_limit_NEGATIVE` the workers take the owner's plan and all returns as given. They don't count that the owner couldn't pay. So it says that such
  votes and best plans can't fit together, and not that people who saw this would vote the same way.
- Nothing is said about who is better off. The numbers are examples and are not fitted to data.
