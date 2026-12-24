# The income floor with no last date, and a group that leaves together

Module: `CompleteLoopGroupExit.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopAmendFloor` has a floor of income under every levy rule, and the
right of one household to take its claims out at given returns. Both are for
finite trees. Here there is no last date, and a whole group leaves, so returns,
wages and votes change for everybody.

## PROVED

- `floor_no_last_date`: let every household have some labour, or be impatient enough
  (`β (1 - δ) ^ (1 - σ) < 1`). One band and one number `w > 0` come before the levy rule.
  Under every levy rule in the limits there is a vote equilibrium in the band.
  In every such equilibrium each household earns at least `ℓ j * w` from work at
  every node, and whoever has some labour consumes at least `cLow`, which is above
  zero.
- `group_exit`: under the same condition, at any node, any group of people who work
  takes out all its claims. Each one who stays must have some labour or carry some
  claims. As long as somebody who stays carries claims out, the economy goes on from
  what is left, whichever shock comes next: a vote equilibrium with no last date,
  with its own returns, wages, splits and investment. Claims add up to what is
  left, and goods balance at every node. At the node where the group leaves, goods
  balance too: the group consumes its claims, and the others keep theirs.
- `exit_again`: what goes on meets the conditions of `group_exit`, so another
  group may leave at a later node.
- `less_after_exit`: with less capital at the next date, output there is no higher
  and the return to a unit of capital from output is no lower. This is how prices
  answer.
- `owner_carries_on`: a household that never works carries claims out of every node.
  So everybody who works may leave at any node, as long as one such owner stays.
- The numbers are in `CompleteLoopOneOutcome.group_exit_witness`: in a yearly economy
  with real shocks, one of two households takes out half of all claims at any node.

## NEGATIVE

- `all_leave_NEGATIVE`: when everybody leaves no capital is left. In an economy that
  makes nothing without capital there is no vote equilibrium to go on with.
  `everybody_leaves_NEGATIVE` is that for the core's own technology.
- `idle_leave_NEGATIVE`: if a household that never works takes out its claims, it
  has nothing to live from and there is no vote equilibrium with it.

## Limits

- Those who leave go on working in the economy. Leaving with one's labour would
  change the technology, and is not covered.
- The levels of the new band may be lower than those of the old one.
- Nothing says that leaving is good for the group, or for those who stay. The
  others learn of it at the node where it happens and plan anew.
- The floor of consumption falls with the date and with the chance of a node.
