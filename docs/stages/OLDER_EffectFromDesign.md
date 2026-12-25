# An effect found by design, and how far a score can be off

Module: `EffectFromDesign.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stage 2035 writes an observed gap as effect plus bias, and shows that the gap is the
effect when the bias is zero. That the bias is zero is assumed. Here it follows from how
treatment was given out. Stage 1939 counts correct answers on a set of cases and leaves
out how far such a score may be from the truth. Here that is bounded.

`EstimatorConsistencyBridge` treats the long run of an estimate from repeated draws. It
has no treatment and no bound for a given number of cases, so both are proved here.

## Results

- `gap_is_effect` (**PROVED**): give out treatment by a lot in which each unit has a
  known chance strictly between nothing and all. Weigh each unit by one over its
  chance. The expected gap is the effect on the group, exactly, whatever the units are
  like and however their chances hang together.
- `error_cancels` (**PROVED**): a measurement error that does not depend on treatment
  leaves the expected gap where it was.
- `score_error` (**PROVED**): draw `n` cases, with return, from a pool on which a model
  is right for a part `p`. The part of all draws whose score is off by `e` or more is
  at most `1 / (4 n e²)`.

- `mean_error` (**PROVED**): the average of `n` noisy readings of any number, such as
  capital in the core, is off by `e` or more in a part of all cases that goes to zero.

## Witness and NEGATIVE

- `lean_error_NEGATIVE`: errors that do not cancel in the pool stay for every `n`.
- `lot_witness`: two units and a fair lot, with the effect found.
- `own_choice_NEGATIVE`: the unit that would do better anyway takes the treatment, with
  no lot. The gap is 2 and the effect is 0. The chance strictly between nothing and all
  is what fails.
- `error_by_arm_NEGATIVE`: an error only in the treated units is read as an effect.

## Limits

- One unit's treatment does not touch another unit's outcome.
- The effect is on the group at hand. Carrying it to another group is a further claim.
- In the score bound the cases are drawn from the pool one is asking about.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 2035: zero bias from the design, not assumed.
- 1966 and 1977: an effect against what would have been, and errors of measurement.
- 1939: how far a score can be off.
- 1769 items 1 and 2: an average of noisy readings, and what stays when the errors lean one way.

The older statements and their labels are unchanged. This result stands beside them.
