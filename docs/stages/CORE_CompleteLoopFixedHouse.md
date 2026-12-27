# A household that holds claims and loans with a fixed payment

Module: `CompleteLoopFixedHouse.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

This is a step for a comparison. The core has no loan with a fixed interest. On a finite tree a household
picks claims `a` and loans `d`. One unit of a loan costs `q n` goods at node `n` and pays one good at every
next node. `d` below zero is owed. What is due is at most `D n`, whatever the price.

Claims and loans can be two ways to the same meals. Then the best plan is not one plan. So the
household gets a small dislike of holding a loan, `κ * d ^ 2`, taken off its utility. No goods are used
up by it. It is a device of the proof and goes to zero later.

## PROVED

- `jb_best`: a best plan with claims and loans exists, and eats something at every node.
- `jb_cont`: it is one plan, and moves continuously with returns, incomes and the prices of loans.
- `claims_best`: with its loans held fixed, its claims are the best plan of the core's household whose income has
  the payments of the loans in it.
- `nobody_lends`: when one good for sure costs more than claims that bring as much at every next node,
  nobody lends.
- `nobody_owes`: at the price zero nobody owes.

## NEGATIVE

- `two_ways_NEGATIVE`: without the dislike there can be two best plans. When a loan pays what claims pay,
  one can be put in place of the other and all meals stay the same.

## Limits

- The tree is finite and curvature is above one.
- There is also a top `U n` on lending. In an equilibrium loans add up to zero, so it doesn't bind.
