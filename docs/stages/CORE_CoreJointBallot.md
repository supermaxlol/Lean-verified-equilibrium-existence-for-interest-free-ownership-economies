# One ballot on the split of the levy and on new compute together

Module: `CoreJointBallot.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

In the core each ballot changes one thing at one node: how the levy is split between claims and wages, or how much is invested in compute. Here one ballot may change both. Does an outcome of
the separate votes survive that? It does where a group that decides agrees on both questions. It can fail where two sides are both needed.

## PROVED

- `yBoth`, `moved_now`, `moved_next`: a joint change adds up from the two single ones, and it is the income at the moved plan. Nothing at the node reads the split when investment is worked out.
- `both_line`: whoever gains from a joint change has a gain in the sum of its two slopes, each times how far that ballot moves.
- `agree_survives`, `core_survives`: at a node where a group that decides agrees on both questions, no joint change is carried. "Agrees" is exact: the slope of the split goes one way for everybody in the group,
  and so does the slope of investment. All up, all down, or all zero. A group in which some are pulled one way and others not at all doesn't count. One household that decides alone always agrees with itself (`agrees_one`).
- `slopes_of_votes`: in every vote equilibrium in the band the choices are where the slopes say. The existence proof had only the converse. `package_small` is the tool: what gains at the margin gains.
- `alike_survive`: households in proportion, claims to labour, with one patience and one curvature. They agree on everything, so no joint change is carried anywhere.
- `no_levy_survives`: at a node with no levy a joint ballot is a ballot on investment, so nothing new is carried.
- `package_carries`: a group that decides has two sides, and what one side pays less of the levy the other pays more. If one more unit put into compute is worth more than its cost to the two sides together, a package is carried.
  This is Samuelson's rule for a public good. It is asked for that there is a levy at the node, that the most that is useful to invest is above what the floor on compute asks for, that not all of it is invested, and that the split is inside the menu.
- `no_package`: if that unit is worth no more than its cost to two members of opposite sides in every group that decides, no package with more compute is carried. If it is worth no less, none with less compute is.
- `steady`: when a plan that never changes is an outcome of best plans, with compute that wears out and is made good.

## NEGATIVE

- `package_NEGATIVE`: yearly numbers with no last date. Two owners who don't work, two workers without claims, one vote each, three votes needed. Owners want no more compute and workers want more, and neither side has three votes. So
  the plan never changes. At every node one ballot on both questions is carried, with all four for it: the workers take a little more of the levy, and more is invested.
- `package_proof`: the same economy with compute at a cost where the unit is worth just what it costs to the four together. There the outcome survives every joint ballot.

The example is not on a knife edge. It holds for every cost of compute from `4/5` to `3`. The level of technology follows from that cost, so that the return is worth a patience of `0.96`. Near `0.77` the owners' own slope is zero,
and below it the owners want more compute too, so the plan would not stand even with separate votes. These last two are by hand.

## Limits

- **Voters take prices, returns and capital as given**, as everywhere in the core. So a package need not be better for people in the end.
- **Whether some outcome survives joint ballots in every economy is OPEN.** With three people whose slopes point three ways, some majority gains from a package at every choice inside the menu. That is by hand.
- One node at a time. A package over several dates is not here.
- `package_carries` needs both sides in one group that decides. Where one side decides alone the first result applies if it agrees within itself.
- The example has a certain future. The general results hold with shocks and closures, and most of them with small loans.
- The separate votes stay the core's rule. Nothing here changes it.
