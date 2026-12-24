# Chosen hours on the infinite tree, from primitives

Module: `CompleteLoopHoursInfinite.lean`. Label: **PROVED** for curvature above one. Author: Shehzad
Ahmed.

`CompleteLoopHoursTree` shows that the economy at chosen hours is the tree economy with output at
chosen hours, compute rent `rentH` and the cost of work added to the levy, and proves `Prim`,
`RentHyp` and both output ratios. These are the inputs of `infinite_conditions`, so `IHyp` and the
finite equilibria in one band follow, and `infinite_tree_equilibrium` gives the limit.

| Result | Content |
| --- | --- |
| `hours_infinite` | From primitives, at every node of the tree with no last date: capital in the band; labour and compute markets clear at chosen hours; claims add up to capital; dues add up to the levy; goods balance with compute's rent paid to claims; each joint plan of claims and hours is feasible, keeps consumption above the cost of work, catches up with every feasible joint plan with positive net consumption, and has a convergent value. |
| `goods_node_cl` | Goods balance from clearing alone, any rent. |
| `yearly_hours_infinite` | Yearly numbers: a cut with chance `1/4` after every history closes financing, the next quiet date reopens it, compute's rent is positive, both households work. |
| `levy_too_large_inf_NEGATIVE` | Drop the bound on the levy: some household has no feasible joint plan at the root, whatever capital is. |

Gaps. Curvature above one; catching up among rival joint plans with positive net consumption, with no
borrowing. The levy rule, the law of shocks and `ClosureRare` are inputs; the vote on the levy split is
not joined. Hours have no wealth effect and the levy on wages is at a constant rate. The hours file
needed one line to match the newer `TreeSolved` (any bound on the floor): `bb92cb1`.

Leaks, named. Compute capacity is fixed forever, with no wear and no cost; in the final theorem it must wear out
and be paid for from the rent, as the votes do. The levy is counted as used up in goods balance, but the institution
uses only its administration cost; the rest has no receiver here.
