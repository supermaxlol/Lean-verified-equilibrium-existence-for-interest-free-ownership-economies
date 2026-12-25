# Sharing out a recovery key

Module: `SharedRecoveryKey.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stage 1918 hands a recovery key to guardians as parts that add up. It leaves open how to
share a key so that some of the guardians are enough, and what those who are too few learn.
Shamir's method answers both. The key is the value at zero of a polynomial, and each
guardian holds its value at a point of their own. Mathlib has interpolation, and nothing in
the library shares a secret, so the two facts are proved here.

## Results

- `enough_rebuild` (**PROVED**): any `k` guardians rebuild the key, whoever they are and
  however many there are.
- `too_few_learn_nothing` (**PROVED**): fewer than `k` guardians. For each key at all there
  are polynomials that give them just the parts they hold. With `k - 1` guardians there is
  exactly one for each key, so all keys are equally likely when the polynomial is drawn
  evenly.
- `lost_and_added` (**PROVED**): with `n` guardians the key survives the loss of any `n - k`.
- `new_parts` (**PROVED**): parts of a second polynomial with zero at zero can be added to
  every part. The key stays, so old parts can be replaced without rebuilding it.

## Witness and NEGATIVE

- `three_guardians`: two of three over the field with 101 elements, for the key 42.
- `sum_NEGATIVE`: Stage 1918's parts add up to the key. Lose one and the others fit any
  key, so nobody can recover. And all but one can be sure the key is no less than their sum.
- `false_part_NEGATIVE`: one guardian who gives a false part changes the key that is rebuilt,
  and nothing in the parts shows it. So honest guardians, or more than `k`, are needed.

## Limits

- What `k` should be and who is trusted are choices of the holder.
- The polynomial has to be drawn evenly and in secret. That is practice, not proved here.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1918: sharing out the recovery key and honest guardians.

The older statements and their labels are unchanged. This result stands beside them.
