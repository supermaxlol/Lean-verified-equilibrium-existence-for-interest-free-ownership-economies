# Independence found from ownership, appointment, funding and information

Module: `AuthorityFromTies.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stages 1839, 1846, 1847, 1950, 1990 and 2028 say when a reviewer, a verifier or an
auditor is independent. Each takes as given who controls whom, or who funds and
appoints whom. This file starts from the ties themselves: the part of each
institution's shares, seats, budget and information that comes from each other one.
Control, and so independence, is worked out from them. `IndependentOf` (1839),
`EffectivelySeparated` (1846) and `SubstantivelyIndependent` (1990) are used as they
stand.

## Results

- `one_holder` (**PROVED**): in each kind of tie at most one institution holds more
  than half.
- `top_exists` (**PROVED**): when holding never runs in a circle, everyone has someone
  at the top of the chain above them, or stands alone.
- `free_independent` (**PROVED**): when no institution is above both, along chains of
  any length and any mix of ties, the two are independent in the sense of 1839 and
  1990, whichever top is read as the controller.
- `independent_iff_free` (**PROVED**): when nobody has two holders, the two notions are
  the same.
- `separated_from_ties` (**PROVED**): a table of powers is separated in effect when
  holders of incompatible powers have nobody above both.

## Witness and NEGATIVE

- `ties_witness`: a ministry owns most of the registry, a foundation pays most of the
  verifier's budget, and the two are independent.
- `mixed_ties_NEGATIVE`: one institution owns most of the registry and pays most of the
  verifier's budget. Every test of Stage 1990 passes, tie by tie. Yet one institution
  is above both. So the test of 1990 must be read along mixed chains.
- `two_holders_NEGATIVE`: with two holders over one institution, the choice of one of
  them as the controller hides the other.

## Limits

- Holding means more than half. Control with less, by agreement or custom, is not
  seen.
- The parts are data. What they are for a real institution is a matter of evidence.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1814, 1839, 1846, 1847, 1851, 1852, 1950, 1990 and 2028: independence worked out from ownership, appointment, funding and information.

The older statements and their labels are unchanged. This result stands beside them.
