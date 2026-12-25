# Newcomers without end: what labour adding up allows and forbids

Module: `CoreEndlessNewcomers.lean`. Label: **PARTIAL**, with the limits named below. Author: Shehzad Ahmed.

`CoreNewcomers.births_loop` (**PROVED**, on main) lets finitely many people join
with work and no claims. Its stated limit is that endlessly many newcomers stay
**OPEN**: the list of people is finite, and `CoreNewcomers.Joins.able` gives each
joiner a fixed positive amount of labour for ever, while labour adds up to one
(`CoreNewcomers.Joins.sum`).

This file settles the labour side of that limit, and no more.

## Results

- `present_bound` (**PROVED**): at any node, the number of people who are there
  with labour at least `l` each, times `l`, is at most one. It rests on
  `CoreNewcomers.Joins.sum` and `CoreNewcomers.Joins.nonneg` by name.
- `uniform_floor_NEGATIVE` (**PROVED**): so entry without end at one fixed
  positive labour floor is impossible. However many dates there are, some date
  would need more labour than there is. The floor must shrink from cohort to
  cohort (`floors_must_shrink`).
- `shrinking_shares` (**PROVED**, witness): shrinking floors are not ruled out
  by labour adding up. Shares `1/2, 1/4, 1/8, ...` are each positive and any
  finite number of them add up to at most one, so infinitely many newcomers
  can each hold a positive part of the work.
- `present_witness` (**PROVED**): `present_bound` applied to the yearly
  economy of `CoreNewcomers.joins_present`.

## Limits

- **PARTIAL / OPEN**: an equilibrium with endlessly many newcomers is not
  built here. The finite list of people, the capital band and the voters'
  weights in `CoreNewcomers` still stand in the way. What is proved is the
  exact labour boundary any such equilibrium must meet: floors shrink, and
  shrinking floors are consistent with labour adding up to one.
- Nothing here joins endless arrivals to steady growth (`CoreGrowth`), to
  families (`CoreFamilies`, where births without end are already proved
  inside a fixed family labour share), or to named sector stocks
  (`CoreSectors`).
