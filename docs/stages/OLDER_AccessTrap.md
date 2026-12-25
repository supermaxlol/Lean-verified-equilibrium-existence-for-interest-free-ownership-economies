# When access feeds back on itself: the trap derived from production

Module: `AccessTrap.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stages 1854 to 1860 show a loop: who is approved earns more, and who earns more is
approved. The steps of the loop, five more income and two more repayment, are given
there by hand. Here they come from production. A person puts back a part of output each
date and loses a part of capital to wear, as the capital law of the core has it. A gate
asks for a least capital, and gives a facility to those who have it.

`EndogenousEntryScale` treats fixed costs of a firm at one date. It has no path over
dates, so the paths are treated here.

## Results

- `never_in` (**PROVED**): when a person's own growth stops below the threshold, that
  person never gets access, whatever the facility would do for them.
- `gets_in` (**PROVED**): when own growth would carry a person past the threshold, that
  person gets access at some date without help.
- `access_iff` (**PROVED**): with output `A x^α`, a part `s` put back and wear `δ`, a
  person who starts below the threshold ever gets access exactly when the threshold is
  below `(s A / δ)^(1 / (1 - α))`. The start does not matter, only that it is not zero.
- `stays_in` (**PROVED**): when the facility keeps a person at the threshold above it,
  access once had is never lost.

## Witness and NEGATIVE

- `trap_witness`: own growth stops at 4 and the threshold is 5. A person at 1 is out for
  ever. The same person given capital 5 once is in for ever.
- `low_gate_NEGATIVE`: with the threshold at 3 the same person gets in alone. So the
  trap needs a threshold above what a person can reach.
- `no_facility_NEGATIVE`: without the facility a person lifted to 5 falls below 5 at the
  next date. So the gift alone does not do it.

## Limits

- One person, at given prices and with a given part put back. The core chooses that
  part. This file does not.
- The gate looks at capital only.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1854, 1855, 1857 and 1860: the steps of the loop from production in place of +5 and +2.
- 1877 and 1980: a step that is not stipulated.

The older statements and their labels are unchanged. This result stands beside them.
