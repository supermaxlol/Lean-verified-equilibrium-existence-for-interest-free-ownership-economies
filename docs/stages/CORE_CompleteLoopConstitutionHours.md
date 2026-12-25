# The rules and the reserve chosen before the first date, where the levy moves hours

Module: `CompleteLoopConstitutionHours.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopConstitution` lets people choose the voting rule, the range of the ballot and
the levy rule before the first date, in the economy where a vote on the levy leaves hours
alone. Here the vote moves hours, and jumps in the cost of the institution come, both the
ones that last and the ones that pass. What people choose is a **package**: a voting rule,
the range of the split of the levy, and the reserve that the levy refills to. A larger
reserve means a larger levy, fewer closures, and less output from work.

At a node, voters who look at that node only always cut the reserve
(`CompleteLoopAmendSizeHours.reserve_cut_NEGATIVE`). Here voters compare whole economies, so
the closures that a reserve prevents count too.

## PROVED

- `package_outcome`: every package within the fixed limits has an outcome: the loop with
  bills, votes that move hours, and no last date (`BillLoop`), with investment in compute
  paid out of its rent.
- `package_worth`: every household's worth in every outcome is a finite number.
- `package_stands`: with `m` packages and a first constitution with a quota of at least
  `1 - 1 / m`, some package is beaten by no other, whatever outcome is picked for each.
- `package_witness`: yearly numbers, with a cut, a jump that passes and jumps that last. The
  packages are votes by claims with a reserve of 100 units, votes by claims with a reserve
  of 300, and one household, one vote with a reserve of 100. Two thirds decide.

## Limits

- The choice is made once, before the first date, by a first constitution that is given.
- Which package stands is not computed, and it may depend on which outcome is picked.
- Every reserve on the menu covers every jump that passes. A smaller one is outside the
  limits here.
- The other limits are those of `CompleteLoopHoursVoteLasting.lasting_hours_loop`.
