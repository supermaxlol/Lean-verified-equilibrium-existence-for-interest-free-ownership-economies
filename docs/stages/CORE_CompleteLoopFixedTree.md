# Loans with a fixed payment on a finite tree

Module: `CompleteLoopFixedTree.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

This is a step for a comparison. The core has no loan with a fixed interest. The economy is that of
`CompleteLoopVoteTree`. Beside claims, households may lend and owe at a fixed payment. What `j` owes for
the next date is at most `D j n`. Loans add up to zero at every node, at a price `q n`.

## PROVED

- `fixed_point_loans`: on every finite tree there are prices of loans, decisions and best plans at which claims add
  up to capital and loans add up to zero. The ballots are read with a small smoothing, `sg N`.
- `price_clears`: the reason. The price of a loan stays between zero and `1 / (1 - δ)`. At the top nobody lends, since
  claims keep at least `1 - δ` of their worth at every next node. At zero nobody owes. So demand and supply
  meet in between.
- `loans_range`: capital stays in the band of the core. What one gets from loans another gives, so goods
  are as in the core.
- `fixed_on_every_tree`: from primitives, one band and one `ε > 0` serve every finite tree and all limits up to `ε` times a
  household's labour.

## Limits

- The tree is finite, every household works, the ballots are smoothed, and holding a loan is a little disliked. All
  four are devices. They go away together in the limit, in `CompleteLoopFixedForever`.
- A price above one is not ruled out. Then the interest is below zero, but not below `-δ`.
