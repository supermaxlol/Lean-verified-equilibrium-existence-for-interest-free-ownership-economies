# Small limits on loans lead back to the core as they go to zero

Module: `CompleteLoopBorrowZero.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopBorrowForever.small_limit_loop` finds an equilibrium for each small limit on loans. With
the limit zero it is the core. This file asks whether the two fit: do equilibria with ever smaller
limits come near an equilibrium of the core?

**The theorem to cite is `back_to_core`.**

## PROVED

- `back_to_core`: take any limits on loans that go to zero node by node, and any vote equilibria at
  them with decisions in one band. Then a part of them converges, node by node, to a vote
  equilibrium of the core. Capital, capacity, the split, investment and every household's claims
  converge. And for limits `s / (q + 1)`, where `s` is any small limit, there are such equilibria.
- `small_limits_closed`: the same for limits that converge to any limits, not only to zero.
- `zero_witness`: the yearly economy of `CompleteLoopLoansUsed` meets all conditions, with limits above
  zero at every node.

The steps:

- `catch_closed`: best plans with no last date converge to a best plan. This is
  `CompleteLoopTreeCatch.catch_limit`, where plans were best on trees cut at a last date.
- `slopesF_of_votes`: when no ballot beats the plan in force, the slopes of the ballots are right. This
  is the converse of `split_unbeatenF` and `invest_unbeatenF`. So it is about every equilibrium
  and not only about those that `small_limit_loop` finds.
- `loans_closed`: so a limit of equilibria is an equilibrium.

## NEGATIVE

- `fixed_limit_NEGATIVE`: drop only that the limits go to zero. There are limits as small as one likes
  with an equilibrium in which a worker owes at every date. That is no equilibrium of the core.

## Limits

- The band for capital and capacity is asked of the equilibria (`InBand`). `small_limit_loop` gives one
  in it for every small limit. That every equilibrium with no last date lies in it is **OPEN**.
- A part of the sequence converges, and not all of it. If the core has more than one equilibrium,
  other parts can lead to another. Uniqueness is not claimed.
- Not every equilibrium of the core is shown to be such a limit. That is **OPEN**.
- Convergence is node by node. Nothing is said about how fast, or about all nodes at once.
- The rule that a limit wears down while financing is shut is assumed here too (`Lims.shut`).
- In `zero_witness` it is not shown that somebody owes. That is `fixed_limit_NEGATIVE`, where the
  first year's wages move with `ε`.
