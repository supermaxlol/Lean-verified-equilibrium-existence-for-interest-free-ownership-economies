# Ownership as separate rights

Module: `CoreSeparateRights.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

One claim of the core brings four rights at once: a part of what capital earns, votes, the right to sell, and what is left after the levy is
paid. Which of them does the core need in one hand?

## Results

- `rights_apart` (**PROVED**): each right may come from its own table, and there is still a complete loop with no last date in a band above
  zero. Votes may go to anybody, whatever claims they hold, as long as at least half has to carry. A part of output may go to people by
  a right that can't be sold and brings no votes. The ballot on who bears the levy may be any range, a single point included. So the
  existence proof doesn't use that votes follow claims, nor that all income from capital does.
- `paid` (**PROVED**): what each right brings at every node.
- `votes_only` (**PROVED**): two economies differ only in who carries a vote alone at the first date. The split of the levy goes to opposite
  ends of the ballot, in every outcome, and each of the two households owes less with the votes than without.
- `rights_witness` (**PROVED**): yearly numbers. Two owners hold the same claims and the same unsold income right. Whoever holds the votes owes
  less of the levy at the first date.
- `sale_kept` (**PROVED**): an equilibrium in which some households never sell is also one when they have no right to sell. `sale_iff` (**PROVED**): and only then.

## NEGATIVE

- `sale_used_NEGATIVE`: the right to sell is used. In a certain future with financing open, an owner who is less patient than another of the same
  curvature sells in every vote equilibrium in a band above zero. None of these is an equilibrium in which that owner can't sell.
  `sale_witness` has yearly numbers.

## Limits

- "Sell" means to carry out less than what is left of the claims after wear.
- That an economy without the right to sell has no equilibrium at all is not claimed. Its existence is **OPEN**, and so is an example for `sale_kept`
  in which a household with claims never sells.
- `votes_only` is about the first date. The two owners differ in how much they work. If they were alike in everything they would vote alike.
- `votes_only` and `rights_witness` compare what each owner owes of the levy at that date. They don't say who is better off over the whole future.
- The tables are given. Trade in votes or in unsold income rights is **OPEN**.
- Wear falls on claims alone, as in the core.
