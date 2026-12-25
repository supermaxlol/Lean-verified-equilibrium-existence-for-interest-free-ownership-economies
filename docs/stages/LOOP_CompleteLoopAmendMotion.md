# A challenge to the levy rule, when voters look at their own dues

Module: `CompleteLoopAmendMotion.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `motion_gain_le`: a motion that opens no gate is worth at most the dues it saves, valued at the household's
  own marginal utility and chances.
- `free_gate`: a shut gate that does not bind is not missed.
- `payers_decide`: under votes by claims those who owe part of the levy are decisive.
- `no_levy_stands`: with two dates, a rule that charges nothing stands against every other rule; with
  `last_levy_falls` this settles two dates.

## What is assumed

- Anyone at a node may move to replace the levy rule from there on; a household gains when it has a plan keeping
  the new gates' limits, changing nothing outside the subtree, with more expected utility at the new dues.
- Voters look at their own dues and their own gate, and take returns, output, later splits and later investment
  as given.
- Curvature is above one and patience is positive in the headline results.

## What fails

- `last_levy_falls` and `last_levy_falls_claims`: the levy one date before the end is voted down, on every
  finite tree, in every equilibrium.
- `tight_levy_falls`: this happens in the core; the economy of `votes_tight` has an equilibrium from primitives
  in which the challenge carries at every such node.
- `no_claims_NEGATIVE`: a household that holds no claims gains from ending the levy at every node, not only near
  the end.
- `arrears_NEGATIVE`: a skipped levy owed later does not protect the levy, even when it comes back at more than
  twice the return on claims.

## Where it stops

- A motion is one replacement at one node; voters do not foresee later motions.
- What happens to a motion in the middle of a long tree, under votes by people who add to their claims, is OPEN.
- `arrears_NEGATIVE` is about one household at given incomes and returns, not a whole economy with arrears.
- The tree is finite, the voting rule and evidence standard are fixed, and shocks to the running costs of the
  institution are left out.
