# Who organises, who holds out, and what a measure rewards

Module: `OrganisingAndBargaining.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stages 1965, 1975, 1982, 1988, 1991, 1996, 1998 and 2025 count members, vetoes and
powers. They leave out the cost of joining, free riding, what a threat is worth, holding
out, and gaming of a measure. Each is treated here as a small game with its exact
answer. The split of a surplus is that of `CoalitionBargaining`.

`RepeatedContribution` treats contributions with a smooth payoff. Joining is a yes or no
with a threshold, so it needs its own lemma.

## Results

- `stable_iff` (**PROVED**): joining costs something, and once `m` have joined everyone
  gains, members or not. The groups that nobody wants to leave or join are exactly
  those of `m` members, and the empty one when `m` is two or more.
- `members_only` (**PROVED**): when only members gain, the full group is stable too.
- `threat_unused` (**PROVED**): the part a side gets rises by half of what its way out
  gains, though it never takes that way. So power that is never used still counts.
- `breakdown_iff` (**PROVED**): holders of a veto each name a part. With two or more
  holders there is a stable outcome where nothing passes. With one there is none.
- `gaming_iff` (**PROVED**): when pay follows a measure, all effort goes into the measure
  and none into the thing itself exactly when gaming is the cheaper way to move it.

## Witness and NEGATIVE

- `union_witness`: ten people and a threshold of three.
- `everyone_joins_NEGATIVE`: the group of all ten is not stable, since each can leave
  and still gain. So a count of ten against a threshold of three, as in Stage 1998, does
  not show that the group forms.
- `no_way_out_NEGATIVE`: with no way out for either side the split is even, whatever
  the number of members.

## Limits

- One date, and people who know the game. Trust and custom are not in it.
- The gain of joining is the same for all.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1965: when power that is not used counts.
- 1982: gaming of a measure.
- 1988, 1998 and 2025: the cost of organising, free riding, and which groups last.
- 1991: holding out with a veto.
- 1975, 1996 and 2025: the split of a surplus.

The older statements and their labels are unchanged. This result stands beside them.
