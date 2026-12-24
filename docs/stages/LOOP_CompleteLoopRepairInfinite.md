# The milestone chain under real uncertainty, with no last date

Module: `CompleteLoopRepairInfinite.lean`. Label: **PROVED**, with the gaps named below. Author:
Shehzad Ahmed.

The tree of shock histories has no last date. Households are the core's own, with CRRA utility. They
cannot borrow, and they plan for the chance that a repair fails and closes financing. The milestone
chain holds at every node.

| Result | Content |
| --- | --- |
| `InfiniteEquilibrium` | Feasible plans that clear the market, positive consumption, plans that catch up with every feasible plan with positive consumption, convergent values, capital in its range, and the chain at every node. |
| `infinite_react` | A levy that rises after a failure to cover the next shock. The conditions are on technology, patience, labour and the levy. Nothing is asked of how likely a failure is, and one floor of capital serves every node. |
| `infinite_tight` | The levy of one administration, and two after a failure, leaves nothing over. The same equilibrium exists, and goods balance with the levy split by use. |
| `infinite_bounded` | The same for any levy rule under which no node has more than `k` closures behind it. |
| `infinite_rare` | Any levy rule, when repairs fail rarely enough for `ClosureRare`. Uses `production_infinite`. |
| `flat_ihyp` | Why the condition on the odds goes away. With one floor of capital, utility at the wage floor is bounded, so discounting alone makes it summable. |
| `often_witness` | Curvature four and a cut three dates out of four. The condition on the odds fails, and with the levy that reacts, 1% of output and 2% after a failure, the equilibrium exists and nothing is left over. |
| `flat_infinite_witness` | Curvature two, a cut with chance `1/4`, and a flat levy of 1.5% of output. |

**NEGATIVE.** `fixed_cost_infinite_NEGATIVE`, `flat_goods_NEGATIVE`: with the flat levy at a fixed cost
of a unit in goods, however small, no feasible plans clear the market.

**Remaining gaps.**

- Every shock has a positive chance after every history. The chances may depend on the whole past, but
  the set of possible shocks may not.
- The levy is a share of output. The levy that reacts at a fixed cost in goods is proved on finite trees
  only.
- Nothing in the economy changes the levy yet. Votes are to set it.
- Only `infinite_tight` rules out a levy above what the institution uses. See `CompleteLoopRepairLedger`.
- Compute capacity is free. It is the same at every node, costs nothing and never wears out.
- Best means catching up, among plans that always consume something.
- Curvature is above one, every household has some labour, and depreciation is strictly between zero
  and one.
- Whether `ClosureRare` is the weakest condition for rules that let closures pile up is **OPEN**.
- Households do not trade old claims at a closed node.
