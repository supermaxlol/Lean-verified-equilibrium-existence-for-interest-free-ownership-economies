# Patient owners who never work

Module: `CompleteLoopPatientOwner.lean`. Label: **NEGATIVE**, proved, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopVoteTreeCut.vote_equilibrium_no_last_date` has one condition on a
household that never works: `β (1 - δ) ^ (1 - σ) < 1`. Can it be dropped? No. Here
is an economy that meets every other condition and has no vote equilibrium with no
last date.

## PROVED

- `finite_value`: with financing open, the best plan of a household that never works
  has a finite value. If its value fell without end, carrying a little more out of
  every node would beat it.
- `save_more`: with financing open, no household gains by carrying more out of a node.
- `patient_finite`: in the economy below, every finite tree has a vote equilibrium. So
  it is only the step to no last date that fails.

## NEGATIVE

- `patient_owner_NEGATIVE`: one worker and one owner who never works, with patience
  `0.9`, curvature two and half of capital worn out at each date. At each date the
  levy takes nearly all of the wage with chance `1/4`, and nothing otherwise. All
  conditions of the existence theorem hold but one: `β (1 - δ) ^ (1 - σ) = 1.8`.
  There is no vote equilibrium with no last date, at any floor on capacity up to the
  first capacity.

## Why it fails

The worker fears the levy and saves at every date where it does not come. So capital
stays high and its return stays below `0.59` (`path_floor`, `path_return`). Along the
dates with no levy the owner's claims lose more than two fifths at each date. The
chance of such a history falls by a quarter only. A patient owner counts these poor
histories so heavily that every plan is infinitely bad, and none is best.

## Limits

- The condition is enough, and it can't be dropped. It is not shown to be necessary in
  every economy: when returns stay high a patient owner may do well.
- The economy is made for the proof. Capital's share is one hundredth and half of
  capital wears out at each date. The numbers are not fitted.
