# Rules over many dates: voted, admitted, repeated

Module: `RulesOverManyDates.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stage 1872 changes the rule once, from stocks that are given. Stage 1287 has a vote over
rules with no last date, for a menu with no content. This file puts the two together.
Each item of a finite menu is a state of Stage 1872, with its rule, its proposal, its
procedure and its money in politics. A proposal can be voted on only when the step of
Stage 1872 admits it, and voters look at all later dates.

## Results

- `voted_and_admitted` (**PROVED**): for every finite menu, nonnegative votes, quotas of
  at least one half and patience below one, there is a consistent way to vote. Each
  adopted move is the step of Stage 1872, each voter's value counts every later date,
  and the rules in force have a long run law.
- `rules_settle` (**PROVED**): when votes are yes or no, the rule in force ends in a
  fixed rule or a cycle, reached within as many dates as the menu has items.
- `numbered_rest` (**PROVED**): Stage 1849 gives each new rule a new number. So numbered
  rules never come back, and only what they say can go round.
- `veto_by_weight` (**PROVED**): a voter whose weight is at least the part of the votes
  above the quota can stop every move that voter does not gain from.
- `kept_for_good` (**PROVED**): a rule that a deciding group prefers to the proposal is
  kept at every date. So a rule can entrench itself through the quota it sets.

## Witness and NEGATIVE

- `cycle_witness`: three voters and three rules in a circle, each step admitted, and the
  rule in force never rests.
- `lower_quota_NEGATIVE`: the same voter, the same weights, and a quota of one half. The
  veto is gone.
- `refused_step_NEGATIVE`: with captured oversight the step is not admitted, and then no
  vote moves the rule.

## Limits

- One proposal in each state. Who writes it is given. `AgendaAndTurnout` shows how much
  that matters.
- The menu is finite. A rule not yet thought of is not on it.
- There may be many consistent ways to vote, as `equilibrium_not_unique` shows. So no
  forecast of one path is claimed.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1815, 1816, 1869, 1872, 1880, 2003 and 2021: rules proposed, admitted and voted on at every date.
- 1878: existence for a finite menu. Uniqueness fails by `equilibrium_not_unique`.
- 1879 and 2029: where rules end, vetoes and entrenchment.

The older statements and their labels are unchanged. This result stands beside them.
