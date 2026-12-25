# Households on the event tree at given returns and incomes

Module: `CompleteLoopVoteTreeHouse.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved
- `clm_best`, `clm_unique`, `clm_floor`: at any numbers in the range `Num` a
  household has a best plan of claims, it is the only one, and it never consumes
  below the floor.
- `clm_cont`: the best claims move continuously with the returns and the incomes
  together, by Berge's theorem in the form of
  `CompleteLoopTree.argmax_value_continuousAt`.
- `first_order`: at a best plan, moving toward any plan that keeps the limits does
  not raise expected utility, to first order, including at zero claims and closed
  nodes, with no Euler equation needed.
- `gain_le`: when incomes change, what a household can gain by any new plan is at
  most the change in incomes, valued at its own marginal utility and chances.

## What is assumed
- A return `r n` and an income `y j n` at each node are given (`atNum`); every use
  only has to supply the numbers, in the range `Num`.
- Curvature is one number per household and is not one.
- For `gain_le`, the new plan keeps the limits and consumes a positive amount at
  every node under the new incomes.

## What fails
- `wealth_ranking_NEGATIVE`: value the change at the return on claims instead of the
  household's own marginal utility, and a household at zero claims can have higher
  wealth while no plan it can follow is as good as before.

## Where it stops
- The tree is finite, and production and prices are not in this file: the numbers
  are given, not derived.
- `gain_le` replaces lifetime wealth where a household may be at its borrowing
  limit; it does not by itself give an equilibrium.
