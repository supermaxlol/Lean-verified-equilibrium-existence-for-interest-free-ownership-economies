# What a locked rule costs, and what bounds it

Module: `CoreLockCost.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`CoreBothKeep` has two towns at rest, each keeping its own first rule. This file says what people eat in each, and what no vote can pass.

## PROVED

- `rest_shifts_all`, between two rests: moving the whole levy from work to claims leaves a household without claims with **less**, when capital's part of output is below labour's. The split gives it more of the wages. Capital is
  lower, and wages fall by a little more than that.
- `rest_bound`, between two rests: for any two splits on the ballot, one bound holds for every household at once, whatever its claims and work. It goes to nothing with the width of the ballot.
- `lose_at_given_prices`, `little_to_lose`, at given prices: under any path of splits, whoever keeps its claims as they are eats less at a node by at most the ballot's width times the levy times the gap between its part of the
  work and of the claims. Shocks, closures and the limit of no debt are in.
- `narrow_range`, at given prices and at rest: a narrower ballot makes the most that can be lost smaller, in proportion. It makes the gap that is enough to keep the rule smaller too, also in proportion. `narrow_locks`: for whoever is below its
  part of the work, however little, some width is so small that it keeps its rule.

## NEGATIVE

- `heads_keep_costs_NEGATIVE`: the majority keeps a rule that leaves it with less. In the two towns of `CoreBothKeep.both_charters_keep`, everybody eats less at rest in the town that votes by heads. The first household has
  between 0.94% and 0.97% less, the other two between 0.45% and 0.49% less. Still that town keeps its rule. Voters take prices and capital as given, so they don't count this.

## What is old here

That a tax on capital falls on wages in the long run is old: Chamley (1986) and Judd (1985). We do not claim it. What is added is that a majority keeps such a levy by its own rule.

## Limits

- The rests are compared, not the way from one to the other. On the way the majority may gain, since wages have not fallen yet. That is not shown here. Each rest has compute that is just enough for its capital, so compute
  differs too. Everybody has the same patience.
- `rest_shifts_all` needs capital's part below labour's (`α < ω`). When they are equal the two meals are the same, and above that the sign turns. Neither is stated as a theorem.
- A bound between two equilibria that are not at rest is **OPEN**.
- The range is given. Whoever writes it decides the bound. If the range is on a ballot too, the question starts again one step higher, and `CoreOpenClause.clause_open` is what wealth can't close.
- A narrow range does not open a lock. It makes it worth less, and easier to hold. Nothing here says who owns which part of the claims.
