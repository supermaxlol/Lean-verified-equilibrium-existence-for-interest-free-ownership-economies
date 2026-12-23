# Repair that can fail, in an economy where households see the risk

Module: `CompleteLoopRepairTree.lean`. Label: **PARTIAL**. The chain is proved at every node for any
equilibrium with capital above a positive floor. The equilibrium and the floor are assumed here, and
supplied in `CompleteLoopRepairEquilibrium`. Author: Shehzad Ahmed.

Households choose claims at every history of shocks. They know the chances, the levy at each history
and where a failed repair will have closed financing. They cannot borrow. The levy can react to past
shocks.

| Result | Content |
| --- | --- |
| `tree_chain` (PARTIAL) | Every plan is best against the risk. The economy's links hold at every node. Every node follows from its parent by one shock and one try at repair. The institution's links hold where financing is open. Claims fall and capital wears out where it is closed. |
| `chain_on` | The chain at a node, on a tree of any size, for feasible plans that clear the market with capital above a floor. |
| `full_chain_iff` (PARTIAL) | The full chain holds at a node exactly when financing is open there. |
| `covers_up` | Wages that cover the levy at the floor cover it at any capital above. |
| `share_covers_iff` | A levy that is a share of output is covered at every capital or at none. |
| `goods_survives`, `tree_survives` | A levy of `lev` units at `c` goods each is covered after `k` failures in a row if `lev * c < q ^ k` times labour's share of the starting output. |
| `raise_reopens`, `raise_run` | A rule that raises the levy after a failure to an amount that covers the next shock never has two failures in a row. |

**Failures in a row.** With a levy that is a share of output, as in the core, failures never make it
unaffordable. With a levy at a fixed cost in goods they do.

**Witnesses.** In `CompleteLoopRepairEquilibrium`.

**NEGATIVE.**

- `fixed_cost_NEGATIVE`: with a levy of at least `c0 > 0` goods, no equilibrium has `runBound`
  failures in a row or more. Capital cannot be rebuilt while financing is closed. `runBound` is a
  formula in technology, `c0` and the capital at the start.
- `fixed_levy_NEGATIVE`: if one shock is always possible and never covered, a tree longer than that
  has no equilibrium at all.

**Remaining gaps.**

- Existence and the floors are assumed in `tree_chain`.
- The horizon is finite. The levy at the last date buys no repair.
- The levy rule, the unit cost and `q` are given.
- Households do not trade old claims at a closed node.
- Full depreciation is left out, since nothing survives a closed node.

Two gaps that hold here too:

- The whole levy is booked as used up. `CompleteLoopRepairLedger` splits it by use, and gives the rule
  under which nothing piles up.
- Compute capacity is free. It is the same at every node, costs nothing and never wears out.
