# The size of the levy on the ballot, where the levy moves hours

Module: `CompleteLoopAmendSizeHours.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopAmendSizeExact` has a vote on the size of the levy in which voters look at
their dues only. In `CompleteLoopHoursVoteJoin.hours_loop` a levy on wages moves hours,
output and compute rent, so such voters miss something. Here they count it.

**The reading.** At a node, a voter who thinks about another size counts all that the size
does at that node: its own dues, and hours, output and rent at the new levy on wages.
Capital, compute, the split, investment, the gates and all later nodes are taken as
they are. This is how `hours_loop` reads a vote on the split.

## PROVED

- `size_change`: a smaller size raises the income of every household that holds claims,
  whoever bears the levy, and of every household that works when part of the levy falls
  on wages. A larger size raises nobody's income.
- `size_ballot_hours`: so the levy in force at a node stands against a menu of sizes exactly
  when no size on the menu is smaller. It is enough that the holders of claims can carry
  a vote together. Nobody needs labour.
- `size_hours_equilibrium`: from primitives, the loop with no last date in which people vote
  on who pays and on investment, and hours move with each. At each node every smaller size
  beats the levy in force, and no other size does. Those smaller sizes are exactly the ones
  that shut financing after a quiet date. So the tight levy stands only on a ballot that
  leaves them out.
- `size_hours_witness`: yearly numbers. At the first date the sizes that win are those below
  100 units, 1% of output.

## NEGATIVE

- `reserve_cut_NEGATIVE`: voters who look at one node never keep a reserve. Under the rule that
  refills the stock to one administration and a reserve `R > 0`, the size without the reserve
  beats the levy in force at every node. A reserve has to be chosen by voters who compare
  whole economies, as in `CompleteLoopConstitutionHours`, or be a fixed limit.

## Limits

- Labour, the ballot's limits and the voting rule are the same at every node here (`VInf.Plain`).
- Later nodes and the gates are taken as given in this vote. A voter here does not count
  that a smaller size may shut financing.
- Sizes on the menu are at most `lbar` of output.
- The other limits are those of `hours_loop`.
