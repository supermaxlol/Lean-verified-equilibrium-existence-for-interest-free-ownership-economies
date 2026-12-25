# The vote that changes hours, with idle compute and no rule on its use

Module: `CompleteLoopHoursNoRule.lean`. Label: **NEGATIVE**, exact, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopHoursVoteCut.idle_votes` caps the use of compute at what firms want under the
heaviest levy on wages. It was open whether that rule is needed when compute can stand
idle. It is needed for an equilibrium that pays for compute from the rent and keeps its
floor (`Paid`). With no floor there is none at all.

## What fails

- NEGATIVE `no_rule_NEGATIVE`: one economy that meets the other conditions of `idle_votes` and has,
  without the rule, no vote equilibrium with no last date in which investment is paid from
  the rent and compute keeps its floor, whatever the floor is. One with a floor above zero in
  which more is invested than compute earns is not ruled out.
- NEGATIVE `no_rule_no_floor_NEGATIVE`: with no floor on compute there is no vote equilibrium at all.
- PROVED `rule_restores`: with the rule the same economy has, for some floor above zero, an
  equilibrium that pays for its compute that way.

## Why

This is a reading of the proof, not a stated theorem. The exact steps are listed below
it. One owner decides who
pays the levy at the second date. It likes one of two splits best: all on wages, with some
compute idle, or a seventh on claims, with all of it in use. It picks the first when
capital is below a certain amount and the second when it is above. At the switch the
owner is as well off either way, but the worker is paid more under the second. So a worker
who expects the first saves more, and capital ends above the switch. A worker who expects
the second saves less, and capital ends below it. Each forecast undoes itself. That the
rule removes this leap is what one expects. What is proved is that an equilibrium exists.

## Steps, each PROVED

- `owner_picks`: which split earns claims the most, at given capital.
- `owner_leads`: the owner holds more than half of all claims at the second date.
- `second_vote`: a step of the contradiction. If there were a `Paid` equilibrium and the
  owner led in claims at the first date, with capital there a fourth power, the split
  at the second date would be one of two.
- `saves_little`: with patience above zero, curvature above one, `InfOK`, financing open,
  income not below zero, a best plan, and the stated return bound from some date, a
  household carries at most a small part of what it has from that date.
- `gain_here`: with patience above zero, curvature above one, `InfOK` and best plans,
  more income at one date only is a gain in the sense of the vote.
- `idle_too_much`, `full_too_little`: the two contradictions.

## Limits

- It is one economy. It does not say that an equilibrium fails in most of them. Under `SplitBase`,
  where compute is scarce at the start and wears out fast enough, there is one without the rule
  (`CompleteLoopHoursVoteCut.split_votes`). This economy does not meet that.
- The numbers make every step exact. They are not yearly numbers. A date is long, and patience
  is `1/1600`. Whether one such economy at yearly numbers has no `Paid` equilibrium
  without the rule is **OPEN**.
- One split is in force at each node. A split drawn by lot is not in the model.
- The levy's dates and size are given.

In this economy's accounts no interest payment is a use of output. That is a scope
statement for this economy, not a result about other economies.
