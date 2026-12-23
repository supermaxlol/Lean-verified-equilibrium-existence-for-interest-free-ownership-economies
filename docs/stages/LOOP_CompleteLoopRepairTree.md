# Repair that can fail, in an economy where households see the risk

Module: `CompleteLoopRepairTree.lean`. Label: **PARTIAL**. The chain is proved at every node for any
equilibrium with capital above a positive floor. The equilibrium and the floor are assumed. Author:
Shehzad Ahmed.

Households choose claims at every history of shocks. They know the chances, the levy at each history
and where a failed repair will have closed financing. They cannot borrow. The levy can react to past
shocks.

| Result | Content |
| --- | --- |
| `tree_chain` (PARTIAL) | Every plan is best against the risk. The economy's links hold at every node. Every node follows from its parent by one shock and one try at repair. The institution's links hold where financing is open. Claims fall and capital wears out where it is closed. |
| `full_chain_iff` (PARTIAL) | The full chain holds at a node exactly when financing is open there. |
| `covers_up` | Wages that cover the levy at the floor cover it at any capital above. |
| `share_covers_iff` | A levy that is a share of output is covered at every capital or at none. |
| `goods_survives`, `tree_survives` | A levy of `lev` units at `c` goods each is covered after `k` failures in a row if `lev * c < q ^ k` times labour's share of the starting output. |
| `raise_reopens`, `raise_run` | A rule that raises the levy after a failure to an amount that covers the next shock never has two failures in a row. |
| `wear_eq`, `inst_wear` | An equilibrium with production from primitives, for households with a consumption target. |

**Failures in a row.** With a levy that is a share of output, as in the core, failures never make it
unaffordable. With a levy at a fixed cost in goods they do.

**Witnesses.**

- `react_witness`: the levy is 1.5% of output, and 2% after a failure. A cut closes financing, and
  every node after it is open again. A flat levy of 1.5% stays closed after a second cut.
- `share_witness`: the flat levy at a share of output has an equilibrium on a tree of any length.
- `goods_witness`: at a fixed cost, for each length there is a small enough cost with an equilibrium.

**NEGATIVE.**

- `fixed_cost_NEGATIVE`: with a levy of at least `c0 > 0` goods, no equilibrium has `runBound`
  failures in a row or more. Capital cannot be rebuilt while financing is closed. `runBound` is a
  formula in technology, `c0` and the capital at the start.
- `fixed_levy_NEGATIVE`, `fixed_witness_NEGATIVE`: if one shock is always possible and never covered,
  a tree longer than that has no equilibrium at all.

**Remaining gaps.**

- Existence with production for the core's own utility, and the floors, are assumed in `tree_chain`.
- The witnesses use a utility with a consumption target. More is of no use above it.
- The horizon is finite. The levy at the last date buys no repair.
- The levy rule, the unit cost and `q` are given.
- Households do not trade old claims at a closed node.
- Full depreciation is left out, since nothing survives a closed node.
