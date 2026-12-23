# No borrowing on the infinite event tree

Module: `CompleteLoopTreeInfinite.lean`. Label: **PROVED**, given finite equilibria at every date with
capital in node bounds (named gap below). Author: Shehzad Ahmed.

The event tree of `CompleteLoopTree` has a last date. Here the tree of shock histories `IHist S` has
none. The economy is the same `TreeEcon`, with the true period utility. The return and the income at a
node stay general functions of the capital there, so the production economy on the tree fits.
`trunc E T δ` cuts the economy at date `T`, with utility flattened below `δ`.

Conditions (`IHyp`): capital at node `n` in `[m n, Mb n]` with `m n > 0`; return and income continuous
on that interval; an income floor `ybar j n > 0` at every node; claims at the root adding up to starting capital; utility bounded above, continuous and
increasing for positive consumption, and going to minus infinity at zero (`low`); the summed weights
and the summed weighted utility of the income floor both finite.

| Result | Content |
| --- | --- |
| `cns_floor` | Consumption at node `n` is at least `εf j n > 0` at every date `T`, once `δ` is below it. Derived by comparing with the plan that carries no claims. |
| `limit_exists` | Finite equilibria converge at every node along a subsequence of dates. |
| `catch_bound` | Any feasible plan with positive consumption is worth at most the limit plan to depth `N`, plus the weight and the utility of income left beyond `N`. |
| `infinite_tree_equilibrium` | The limit plans keep capital in the node bounds, with capital equal to total claims; are feasible with no borrowing; keep consumption above the floor; catch up with every feasible plan with positive consumption; and have convergent values. |
| `infinite_witness` | Thin: one shock, one household, return one, income two, half of wealth can be carried, utility `-max (1/c) 1`. All conditions hold together. |
| `no_discount_NEGATIVE` | Weight one at every date: no plan has a convergent value. The summed weights cannot be dropped. |

Gaps. The finite equilibria at every date, with capital in the node bounds, are inputs (`hEq`, `hK`).
`CompleteLoopTree.tree_equilibrium` gives finite equilibria but excludes production near zero capital;
production on finite trees with node floors is `CompleteLoopTreeRange` (capital range worker). Joining
the two is next. Curvature below one is excluded, since there `low` fails and the floor is not derived.
Optimality is catching up among rival plans with positive consumption at every node, and rival plans
cannot borrow. Goods balance is not restated for the limit. The witness is thin: satiation makes the
finite equilibria easy to write down; it is not the production economy.
