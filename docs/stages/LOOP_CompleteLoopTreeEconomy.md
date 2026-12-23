# Production on the event tree: one definition

Module: `CompleteLoopTreeEconomy.lean`. Label: **PROVED** for the accounts stated here. Existence
with production is proved elsewhere. Author: Shehzad Ahmed.

The institution's file and the existence proof both need production on a tree of events. This file
has the one definition both use, `prodTree`.

- **Technology.** The single chain's. Output, compute and capital are as in `CompleteLoopOneChain`.
- **Return on claims.** Capital income plus the rent `rn K`, per unit of capital. The core case is
  compute's rent when capacity is short. It goes to the owners.
- **Wages.** Labour's share of output, less the levy, split by labour share.
- **Levy.** `tx n K` goods at node `n`. It may depend on the history and on capital.

| Result | Content |
| --- | --- |
| `TreeEq` | An equilibrium in claims: feasible plans, each best, and capital equal to the claims. |
| `Plans` | Feasible plans that clear the market, on a tree of any size. The accounts need only this (`plan_ain_total`, `plan_goods_core`, `plan_closed_capital`). |
| `ain_total` | Claims brought into a node add up to its capital. |
| `goods_node`, `goods_core` | Goods balance at every node. In the core case compute uses up its running cost alone, so no goods are lost when compute is scarce. |
| `closed_capital` | At a closed node capital carried out is at most the undepreciated part. |

**Gap closed here.** The single chain counts all of compute's share as used up, so its rent goes to
nobody when capacity is short. `goods_core` pays the rent to the owners.

Two gaps that hold here too:

- The whole levy is booked as used up. `CompleteLoopRepairLedger` splits it by use, and gives the rule
  under which nothing piles up.
- Compute capacity is free. It is the same at every node, costs nothing and never wears out.
