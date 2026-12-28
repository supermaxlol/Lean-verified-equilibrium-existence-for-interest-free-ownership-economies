# Who ends with at least what they started with, rule by rule

Module: `CompleteLoopWhoKeeps.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

One question put to every rule on a menu. A rule of the menu (`MenuRule`) is a voting rule,
a range for the split of the levy, and an equal grant of a part of output, which may be
zero. Any levy that the core allows may go with it. The question has two readings: in claims,
and in what people use.

## PROVED

- `in_proportion_keeps`: when all have the same patience and curvature, and each holds the
  same part of the claims as of the labour, everybody keeps exactly the first part of all
  claims, at every node, whatever the shocks, levies, closures and votes. So every rule
  passes. `on_in_proportion` says when a rule leaves an economy so: with no grant always,
  and with a grant when all work the same.
- `no_rule_keeps_claims`: a certain future with open financing, two owners who never work and
  have the same curvature, and one of them less patient. Under **every** rule on the menu, the less
  patient one falls below any part of the claims, again and again. So no rule passes in claims.
- `use_test`: in the same economy the less patient owner keeps some use of goods above zero
  for ever exactly when the grant is above zero. No voting rule, no range on the ballot and no
  levy does it.
- `who_keeps`: both in one statement, for every rule on the menu at once.
- `someone_keeps`: at every node somebody holds at least the first part.
- `who_keeps_witness`: yearly numbers, one worker and three owners. The less patient owner
  starts with four tenths of all claims. With no grant and with a grant of 1% of output there is
  a vote equilibrium with no last date. In both the claims are lost. Only with the grant does
  the use of goods keep a floor.

## NEGATIVE

- `no_rule_keeps_claims` is one: an economy that no rule on this menu passes in claims. The
  condition that `in_proportion_keeps` has and it lacks is equal patience.
- `use_falls_NEGATIVE`: with no grant the less patient owner ends with less use of goods than at
  the first date, from some date on, for good.

## Limits

- Labour, the ballot's limits and the voting rule are the same at every node in
  every statement but `someone_keeps` and `use_floor` (`VInf.Plain`).
- A gap in patience is met only in a certain future with open financing. With real risk,
  `CompleteLoopLongShareRisk` treats two owners who never work, and `CompleteLoopRiskRunsOut` those with wages.
- With a grant the use of goods has a floor above zero. That it ends at or above the use at the
  first date is not claimed.
- The menu has no grant that is locked. `CompleteLoopGrant.lock_floor` gives the floor in
  claims that a lock brings, and an equilibrium with a lock is OPEN. So the way to pass
  in claims is known as a floor only.
- `no_rule_keeps_claims` asks that both owners never work, or that the less patient household has
  some income of its own. An idle owner beside a more patient worker, with no grant, is covered by
  `use_falls_NEGATIVE` and not by the statement on claims.
