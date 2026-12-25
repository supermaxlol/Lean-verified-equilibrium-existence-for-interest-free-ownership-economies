# Powers traced to law: delegation chains, registry entries and suspension

Module: `PowerFromLaw.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stage 1845 assigns powers by hand. Stage 1989 allows one step of delegation, with no
date. Stage 1883 checks that a delegated registry entry has a source, and Stage 1886
has a date of suspension with no one who suspends. This file derives all four from a
law and a list of dated grants. The matrix, the validity test and the registry are
those of the stages.

## Results

- `held_traces` (**PROVED**): whoever holds a power holds it by law, or at the end of a
  chain of live grants that starts at a holder by law.
- `cut_off` (**PROVED**): when no live grant leads into a group, and the law gives the
  group nothing, nobody in it holds the power. So ending the grants at the start of a
  chain ends every power further down.
- `matrix_controls` (**PROVED**): the matrix of Stage 1845 is an output of the law and
  the grants.
- `rooted_authorised` (**PROVED**): a registry entry whose sources end at an entry
  without a source rests on that entry, with the same scope and no longer a term.
- `standing_window` (**PROVED**): a suspension counts only when made by a holder of
  the power, and a later act by a holder ends it.

## Witness and NEGATIVE

- `chain_witness`: law to registry to bank to auditor, and the end of the first grant
  takes the power from both.
- `one_step_NEGATIVE`: under the one step test of Stage 1989, the last delegate keeps
  the power after the first grant ends.
- `self_source_NEGATIVE`: `DelegationSound` of Stage 1883 accepts an entry that names
  itself as its source. The chain must end.
- `no_return_NEGATIVE`: under the window of Stage 1886 a suspended credential is never
  valid again, whoever suspended it.

## Limits

- What the law says is given.
- A power held here is a power on paper. `AuthorityFromTies` treats who stands behind
  the holder.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1845: powers derived from a law and grants.
- 1883: who stands behind a registry entry, and the end of authority.
- 1886: who may suspend, and return.
- 1989: chains of delegation, granting further, and the time of an end.

The older statements and their labels are unchanged. This result stands beside them.
