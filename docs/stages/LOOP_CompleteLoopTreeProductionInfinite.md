# The production economy on the infinite tree, from primitives

Module: `CompleteLoopTreeProductionInfinite.lean`. Label: **PROVED** for curvature above one. Author:
Shehzad Ahmed.

This joins `CompleteLoopTreeRangeInfinite.infinite_from_plain` (from primitives: the conditions `IHyp`
and an equilibrium of the economy cut at every date, with capital in one band) with
`CompleteLoopTreeInf.infinite_tree_equilibrium` (finite equilibria give an equilibrium with no last
date). No equilibrium and no band are assumed.

| Result | Content |
| --- | --- |
| `production_infinite` | From technology, patience, the levy and the law of shocks: a band `[m, M]`, and for every law of shocks with rare closures and every levy rule, plans at every node of the infinite tree with capital in the band equal to the claims carried in; the no-borrowing limit and the limit after a closure kept by choice; positive consumption; catching up with every feasible plan with positive consumption, with true CRRA utility; a convergent value; and goods balance, with compute's rent paid to claims. |
| `goods_cl` | Goods balance at a node from clearing alone: the proof of `goods_node` and `goods_core`, which use only clearing. |
| `yearly_production_infinite` | Yearly numbers: a cut with chance `1/4` after every history closes financing, the next quiet date reopens it, compute's rent is positive. The equilibrium exists. |
| `closures_for_good_NEGATIVE` | Financing closed at every node (no `ClosureRare`): no clearing path has a convergent value. From `closed_for_good_NEGATIVE`. |

Gaps. Curvature above one for every household; below one the consumption floor is not derived.
Optimality is catching up among rival plans with positive consumption at every node, and rival plans
cannot borrow. The levy rule, the law of shocks and when financing closes are inputs (`ILevy`,
`IChance`, `ClosureRare`); votes on the levy and hours are not joined here. Depreciation below one.

Leaks, named. Compute capacity is fixed forever, with no wear and no cost; in the final theorem it must wear out
and be paid for from the rent, as the votes do. The levy is counted as used up in goods balance, but the institution
uses only its administration cost; the rest has no receiver here.
