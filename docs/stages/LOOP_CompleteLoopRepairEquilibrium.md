# The milestone chain under real uncertainty, with no equilibrium assumed

Module: `CompleteLoopRepairEquilibrium.lean`. Label: **PROVED** on trees of any finite length. Author:
Shehzad Ahmed.

`CompleteLoopRepairTree` proves the chain at every node for any equilibrium with capital above a
floor. This module supplies both, from the existence proof in `CompleteLoopTreeRange`. Households are
the core's own, with CRRA utility. They cannot borrow, and they plan for the chance that a repair
fails and closes financing.

| Result | Content |
| --- | --- |
| `institution_equilibrium` | From technology, patience, labour and the levy rule alone, an equilibrium with production exists and the chain holds at every node. One pair of levels `m` and `M` serves every institution, set of shocks, history-dependent law, levy rule within the share `lbar`, and length. |
| `CoreEquilibrium` | What the equilibrium has: best plans under CRRA utility, positive consumption, capital in its range, the law's weights, and the chain at every node. |
| `raise_runBefore` | With a levy that rises after a failure to cover the next shock, no node has more than one closure behind it. One floor of capital serves every length. |
| `institution_goods` | The same chain when a unit of funding costs a fixed amount of goods, if the levy is small enough at the floor. |
| `react_witness`, `react_nodes` | Yearly numbers, a cut with chance `1/4`, and a levy of 1.5% of output that goes to 2% after a failure. The first cut closes financing. The higher levy reopens it at every node that follows. |
| `flat_witness` | The flat levy of 1.5% has an equilibrium at every length too. |

**NEGATIVE.** `fixed_cost_witness_NEGATIVE`: at one and the same fixed cost of a unit in goods, the
levy that reacts has an equilibrium at every length, and the flat levy has none on a long tree.

**Remaining gaps.**

- The horizon is finite, of any length. `CompleteLoopRepairInfinite` has no last date.
- Nothing in the economy changes the levy yet. When it is a share of output, the economy reaches the
  institution only through whether wages can pay. Votes are to set it.
- Plans are best among those that always consume something. `flat_eq` covers all feasible plans, with
  utility held flat below a level no household reaches.
- Curvature is above one, every household has some labour, and depreciation is strictly between zero
  and one. `m` and `M` are proved to exist and not computed.
- Households do not trade old claims at a closed node.

Two gaps that hold here too:

- The whole levy is booked as used up. `CompleteLoopRepairLedger` splits it by use, and gives the rule
  under which nothing piles up.
- Compute capacity is free. It is the same at every node, costs nothing and never wears out.
