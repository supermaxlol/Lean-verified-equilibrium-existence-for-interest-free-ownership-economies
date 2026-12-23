# Where the levy goes

Module: `CompleteLoopRepairLedger.lean`. Label: **PROVED**, with the gaps named below. Author:
Shehzad Ahmed.

The earlier settlement booked the whole levy as used up. The institution uses only what administration
costs. The rest stays in its budget until a cut destroys it. This file accounts for every unit.

| Result | Content |
| --- | --- |
| `step_ledger` | At every step, whether the repair works or fails: the stock and the levy are administration paid, the stock carried on, and what a cut destroyed. |
| `step_reserve`, `cut_to_tight` | The same in goods as the public budget of Stage 1398. The stock is its reserve, a cut is its shock, and the repair works exactly when the reserve reaches its target. Its rate cut turns any levy that pays administration into a levy of one administration. |
| `tight_stock` | A levy of one administration while financing is open and two after a failure. The stock is one administration while open and zero after a failure. Administration is always paid in full. |
| `tight_only` | No other levy leaves nothing over and stays open on quiet dates. |
| `split_goods_on` | Settlement at any node with the levy split by use. |

**NEGATIVE.** `surplus_grows_NEGATIVE`: a levy above administration leaves a stock that grows without
bound. `levy_150_NEGATIVE`: with the levies of 150 used so far it is `100 + 50 k` after `k` quiet dates.
`flat_NEGATIVE`: every flat levy either piles up without bound, or closes financing for good after the
first cut.

**Remaining gaps.**

- A surge in costs is left out of `tight_stock`.
- What a cut destroys is a real loss. It has its own term. Nobody gets it.
- The first stock is given. The stock is held in units, and a node's units are valued at that node's
  price.
- Compute capacity is free. It is the same at every node, costs nothing and never wears out.
