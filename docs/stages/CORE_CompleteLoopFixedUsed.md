# With unlike patience somebody owes, again and again

Module: `CompleteLoopFixedUsed.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

This goes with `CompleteLoopFixedForever`, a comparison with loans at a fixed interest. There it is shown that an
equilibrium is there, but not that anybody owes in it.

## PROVED

- `somebody_owes`: two households work, may both owe, and differ in patience. There is a number `N` for the economy.
  In **every** equilibrium with loans in the band, after every node, somebody owes within `N` dates, if
  financing stays open there. Shocks, levies and votes go on as in the core, and curvature may differ.
- `loans_go_on`: from primitives. There is `ε > 0` such that with financing always open and all limits up to `ε` there is a vote
  equilibrium with no last date in which debts never stop coming, after any history.
- `price_at_zero`: a household that may owe, and neither owes nor lends, values a sure unit at the next date just at its price.
- `eats_floor`, `eats_top`: meals lie between a floor and a top that name no date.
- `owes_witness`: yearly numbers, a levy of 1% or 2% with even chances, two workers of patience `0.96` and `0.94`.
- `no_limit_NEGATIVE`: in the same economy with the limits at zero there is an equilibrium in which nobody ever owes. So the
  condition that both may owe cannot be dropped.

## Why it is so

Say nobody owes on a long stretch. Loans add up to zero, so nobody lends either. Then both households agree with
the price at every node. The less patient one must then become hungrier against the other at a fixed rate, along
some path of shocks. Meals lie between a floor and a top, so this cannot last.

## Limits

- OPEN: when all who may owe have the same patience. Unlike luck may still lead to loans, but that is not shown here.
- It is not said who owes, or how much. The less patient household need not be the one at every node.
- `N` depends on the economy. It is not worked out.
- Both households work. An owner without pay may owe nothing here, since limits go with labour.
