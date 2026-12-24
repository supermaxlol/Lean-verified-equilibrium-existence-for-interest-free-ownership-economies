# Who guards the limits, when there is no last date

Module: `CompleteLoopAmendForever.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `shut_loss`: once financing stays shut, capital wears out, and the loss of a household patient enough against
  wear grows past every bound, for all the shut economy can pay for (`Shut`); `shut_of_alloc` puts every
  equilibrium with capital above zero among those.
- `kept_loss` and `shut_loses`: in the equilibrium in force the loss from any node on is bounded, so from some
  depth on the shut economy is behind by more than any number, at every node.
- `shut_never_carries` and `voters_guard_the_limit`: from primitives, a vote equilibrium with no last date in
  which the motion to end the levy for good carries at no node with a stock below two administrations, provided
  households failing the patience condition are not decisive.
- `income_floor` and `inst_ok`: one floor of income along the whole tree, and every levy rule inside the limits
  meets the conditions with no last date.
- `guard_witness`: yearly numbers with cuts and the tight levy; the motion fails at every node, whoever holds
  the claims.

## What is assumed

- Voters compare whole economies: going on as now, or after the levy has ended for good. Every shock has a
  positive chance after every history.
- Every household has some labour, curvature is above one, no shock is a cost surge, and the rule in force is in
  `Keeps` with `(hi : ℝ) * u ≤ lbar`.

## What fails

- `own_dues_NEGATIVE`: voters who see only their own dues do not guard the limit; a household the shut gate does
  not hold gains from the motion.
- `conditions_clash`: the patience condition used here cannot hold together with `β (1 - δ) ^ (1 - σ) < 1`, the
  condition under which owners who never work are covered elsewhere.

## Where it stops

- Only the lower limit is guarded here; the upper one is in `CompleteLoopAmendGuard`.
- Ending the levy for a while, or a weaker rule that leaves financing shut now and then, is not covered.
- That the economy after the motion has an equilibrium with no last date is not proved; the comparison covers
  any that exists, and all it can pay for.
- Shocks to the running costs of the institution are left out, and the witness is an example not fitted to data.
