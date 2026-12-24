# The exact size of the levy: the smallest allowed size is derived

Module: `CompleteLoopAmendSizeExact.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `openMenu_iff`: a size keeps financing open after a quiet date exactly when it covers the repair cost. The
  menu is defined by that outcome, so the bound is the conclusion, not the definition of the menu.
- `least_openMenu`: the repair cost, times the unit, is on the menu and is its least element.
- `size_exact_equilibrium`: from primitives, an equilibrium with no last date in which people vote on who pays,
  on investment and on the exact size of the levy; at every node the least size keeping financing open after a
  quiet date is unbeaten, and the sizes that beat it are exactly the smaller ones.
- `ySize_sub`: between two sizes, a household's income at the node differs by the size difference times output
  times the part it bears, so a larger allowed size is worse for every household bearing a positive part.
- `size_exact_witness`: yearly numbers; the least size keeping financing open at the first date is 100 units, 1%
  of output, and exactly the sizes below 100 beat it, each closing financing.

## What is assumed

- Votes go by claims with a simple majority, every household has some labour, every shock has a positive chance,
  and no shock is a cost surge.
- The starting institution is viable with budget at most one administration, and two administrations cost at
  most `lbar` of output.

## What fails

- `unrestricted_menu_NEGATIVE`: drop the outcome restriction on the menu and put zero on it; zero wins the vote
  at the first date and closes financing. This ballot does not guard its own lower end.

## Where it stops

- Voters see their own dues; gates, output, returns and the split are taken as given in `ySize`. A size that
  changes hours, output or later splits is not priced here.
- The vote is at one node, on that node's size; a vote on the whole future rule and voters foreseeing later size
  votes are not covered.
- Why the menu's outcome restriction itself stands is not proved here, and shocks raising the running costs of
  the institution are left out.
