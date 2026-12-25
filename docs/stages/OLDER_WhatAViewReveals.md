# What a view reveals: inference from the fields that are shown

Module: `WhatAViewReveals.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stages 1824, 1827 and 1978 control which fields an institution sees. They say nothing of
what it can infer about a field it does not see. This file counts, over the people an
institution deals with, how well the best guess about a hidden field does.

The projection and the fields are those of Stage 1824. `AttackerSuccessBound` and the
view files of the proof stages bound a cheat or a check. They do not count a guess about
a hidden field, so a count is needed here.

## Results

- `reveals_iff` (**PROVED**): a view settles the hidden field of a person exactly when
  everyone who looks the same shares it.
- `blank_no_gain` (**PROVED**): when the hidden field is spread in the same way within
  each look as in the whole group, no guess from the view beats the best guess made
  without it.
- `coarser_blank` (**PROVED**): whatever is worked out from such a view tells no more.

## Witness and NEGATIVE

- `blank_witness`: four people, a lending view that tells nothing about health.
- `proxy_NEGATIVE`: the lending view of Stage 1824 hides health, and in this group
  repayment gives it away for everyone. So the boundary on fields is not a boundary on
  knowledge.
- `joined_views_NEGATIVE`: two views that each tell nothing settle the hidden field for
  everyone once they are put side by side.

## Limits

- Counts are over a given group. Whether real repayment tracks real health is a matter
  of evidence.
- The guesser may use the view and knows how the group is spread. Outside knowledge is
  one more view.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1824, 1827, 1842 and 1978: what can be inferred from the fields that are shown.

The older statements and their labels are unchanged. This result stands beside them.
