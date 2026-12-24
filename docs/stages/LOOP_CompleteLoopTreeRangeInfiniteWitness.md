# No last date: yearly witness and NEGATIVE

Module: `CompleteLoopTreeRangeInfiniteWitness.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `stI_inv`, `kapI_ich`: with the levy of 150, a budget cut closes financing
  after every history, and the next quiet date reopens it after every history,
  also after several cuts in a row.
- `yearly_infinite_witness` (non-vacuity): the yearly economy of
  `CompleteLoopTreeRangeWitness` on the infinite tree, with a cut with chance
  `1/4` after every history. The growth condition `ClosureRare` holds, the
  economy meets `IHyp`, rent at the starting capital is positive, and every
  cut economy has an equilibrium in the band, for every last date and every
  bound on the utility floor.

## What is assumed

- The yearly economy's numbers, as constructed in
  `CompleteLoopTreeRangeWitness`; the levy of 150 and a cut chance of `1/4`
  after every history.
- For the NEGATIVE, the same tree and conditions with the changes named below.

## What fails

- `closed_for_good_NEGATIVE`: drop the limit on closures. With financing
  closed at every node and curvature four, all else at yearly numbers, every
  household's discounted utility falls below every bound along every path that
  clears with no borrowing and positive consumption. `steep_not_rare`: the
  growth condition fails there.
- `only_rare_dropped_NEGATIVE`: the same on the witness's tree, with every
  other condition of `infinite_from_plain` stated and met; only `ClosureRare`
  fails.

## Where it stops

- The numbers are an example and are not fitted to data.
- The NEGATIVE drops the closure limit (financing closed everywhere, curvature
  four); it does not show `ClosureRare` is necessary in general.
