# The vote that changes hours, with idle compute and no rule on its use

Module: `CompleteLoopHoursNoRule.lean`. Label: **NEGATIVE**, exact, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopHoursVoteCut.idle_votes` caps the use of compute at what firms want under the
heaviest levy on wages. It was open whether that rule is needed when compute can stand
idle. It is needed.

## What fails

- NEGATIVE `no_rule_NEGATIVE`: one economy that meets every condition of `idle_votes` and has no
  vote equilibrium with no last date without the rule, whatever the floor on compute, when
  investment is paid from the rent and compute keeps its floor.
- NEGATIVE `no_rule_no_floor_NEGATIVE`: with no floor on compute nothing has to be asked of
  investment. There is no vote equilibrium at all.
- PROVED `rule_restores`: with the rule the same economy has an equilibrium.

## Why

One owner decides who pays the levy at the second date. It likes one of two splits best:
all on wages, with some compute idle, or a seventh on claims, with all of it in use. It
picks the first when capital is below a certain amount and the second when it is above.
At the switch the owner is as well off either way, but the worker is paid more under the
second. So a worker who expects the first saves more, and capital ends above the switch. A
worker who expects the second saves less, and capital ends below it. Each forecast undoes
itself.

## Steps, each PROVED

- `owner_picks`, `second_vote`: the owner's choice.
- `owner_leads`: the owner holds more than half of all claims at the second date.
- `saves_little`: a household with no last date carries at most a small part of what it has.
  This bounds what can still be saved after the vote.
- `gain_here`: more income at one date is a gain in the sense of the vote.
- `idle_too_much`, `full_too_little`: the two contradictions.

## Limits

- It is one economy. It does not say that an equilibrium fails in most of them. When compute is scarce
  at the start and wears out fast enough there is one without the rule
  (`CompleteLoopHoursVoteCut.split_votes`).
- The numbers make every step exact. They are not yearly numbers. A date is long, and patience
  is `1/1600`. Whether it can happen at yearly numbers is **OPEN**.
- A vote picks one split. A split drawn by lot is not in the model.
- The levy's dates and size are given.

No claim pays interest in this economy.
