# What each condition of the dated path is for

Module: `DatedPathNegatives.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stages 1786 to 1789 give one dated path and four headlines on it. Each has a boundary
in bare numbers and says that a counterexample on the same model is missing. Stage 1798
has nine such numbers. Stage 1665 asks for one on its package. This file gives them,
for five of the nine readings of Stage 1798.
Each one changes one given of the witness economy of the dated path, `witnessPar`, and
shows that the headline fails there.

## Results, all NEGATIVE

- `no_patience_NEGATIVE` (Stage 1786): with patience at zero no equilibrium path exists.
  Nobody saves, and capital is gone at the next date.
- `no_capital_part_NEGATIVE` (Stage 1787): with capital's part of output at zero claims
  pay nothing, next shares cannot be worked out, and no path exists.
- `shares_two_NEGATIVE` (Stage 1788): with first shares that add up to two no path exists,
  so ballots weighed by shares add up to one only through that condition.
- `no_start_NEGATIVE` (Stage 1789): without capital at the start no path exists.
- `wrong_legs_NEGATIVE` (Stage 1798): on the witness path itself, five false readings
  fail: payouts as large as output, no wear, saving at patience, a floor that one
  holder leaves room for, and capital that stays.
- `package_NEGATIVE` (Stage 1665): the package without patience below one in its votes.
  Its leg on votes with no last date fails, at three voters and three rules.

## Limits

- These say which conditions are needed. They do not raise the older headlines, whose
  model has output in a straight line in capital. The complete core replaces it.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1665, 1786, 1787, 1788, 1789 and 1798: the missing counterexamples on the same model.

The older statements and their labels are unchanged. This result stands beside them.
