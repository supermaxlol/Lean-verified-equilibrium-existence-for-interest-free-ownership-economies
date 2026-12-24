# Who guards the upper limit on the levy

Module: `CompleteLoopAmendGuard.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `breaks_iff`: a rule breaks the limits of `CompleteLoopAmend.Keeps` exactly
  when it raises more than `hi` somewhere, or less than two administrations at
  a state whose stock is below one.
- `raise_never_gains`: a motion that lowers a household's dues nowhere and
  opens no shut gate is no gain for it.
- `raise_never_carries`: so under a quota of a half or more it does not carry,
  even among voters who see only their own dues.
- `over_limit_witness`: numbers for `breaks_iff`; the yearly rule keeps both
  limits, and a rule that raises 201 breaks the upper one.

## What is assumed

- The quota is at least a half (`1 / 2 ≤ V.rule.quota`), curvature is above
  one, and each household's plan is a best plan at the given returns.
- The motion lowers no household's dues anywhere and opens no shut gate
  (`hshut`, `hraise` in `raise_never_carries`).

## What fails

- No NEGATIVE in this file. The header points to `last_levy_falls` in
  `CompleteLoopAmendMotion`: the same voters end the levy one date before the
  end, so what guards the upper limit does not guard the lower one.

## Where it stops

- A rule above the largest levy that also opens a gate is not covered, nor is
  one that raises dues at some nodes and lowers them at others.
- Voters take returns, output, later splits and later investment as given.
- Whole economies with a levy above the limit are not compared here.
- The tree is finite.
