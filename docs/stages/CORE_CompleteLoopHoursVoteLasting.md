# Cost jumps that last, in the loop where the vote on the levy moves hours

Module: `CompleteLoopHoursVoteLasting.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopHoursVoteJoin.hours_loop` has a vote on the split of the levy that moves
hours, with no last date. It leaves out jumps in the cost of administration that
last. `CompleteLoopRepairLasting.lasting_no_last_date` has those jumps, and there the
vote leaves hours alone. This file has both.

## PROVED

- `bill_hours_loop`: the general form. Take any levy rule, any extra bills and any
  shocks along the histories for which levies cost at most `lbar` of output and
  closures come at most `k` in a row (`InfOK`). Then there is the loop of
  `hours_loop` with the extra bills in it (`BillLoop`): best plans of consumption,
  hours and claims, votes that no decisive coalition can beat, the accounts of every
  node, event and institution at every node, and settlement with every use of output
  named. One band for capital and one for compute serve all of them.
- `lasting_hours_loop`: along every history costs jump for good at most `N` times, and
  each such jump doubles the cost of administration. Jumps that pass may come at
  every date, each at most the reserve `R`. The levy refills the stock to one
  administration at the cost in force and `R`. Then the loop holds. The cost in
  force, the stock and the dates of closure are stated, and extra bills and
  administration are paid in full.
- `lasting_hours_witness`: yearly numbers. After every history a cut, a jump that passes
  and a jump that lasts have chance `1/8` each, and two jumps last. At every node
  the levy is positive, both households work, and moving the levy off wages would
  raise the hours of both.
- `lasting_hours_owner_witness`: the same with an owner who never works.

## NEGATIVE

- `endless_jumps_NEGATIVE`: drop the bound on the number of lasting jumps. When one
  state always brings a jump that lasts, then under every levy rule with a largest
  levy, and in every loop, capital falls below any floor along the history that
  repeats that state. So no band for capital is left.

## Limits

- The number of lasting jumps along a history is at most `N`, and each doubles the cost.
- No extra bill comes on the date of a cut.
- The highest levy, `(2 ^ (N + 1) * administration + R) * u`, has to fit under `lbar`.
- The levy's size and the reserve are rules here, not votes.
- The other limits are those of `hours_loop`: firms use at most the compute they
  would want under the heaviest levy on wages, a household that never works starts
  with claims and has `β (1 - δ) ^ (1 - σ) < 1`, the voting quota is at least one half,
  and uniqueness is not claimed.

## Label

**PROVED**, with these limits.
