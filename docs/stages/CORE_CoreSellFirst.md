# Sell first, then tax claims

Module: `CoreSellFirst.lean`. Label: **NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`CoreRuleKeepsItself` shows that a rule keeps itself when owners who never work decide. This file shows why an owner who works is left out there.

## NEGATIVE

- `replan_NEGATIVE`: a yearly economy at rest. Two households do half of the work each. The first holds a part `s` of all claims, from a half to `0.50002`, and votes are by claims. In the core's vote no
  group gains from another split at any one node. And with the plan of claims in force, the first household never eats more under a later levy on claims. Still, the rule does
  **not** keep itself. At every node a group that is decisive gains from this path: the split stays now, and at the next date the whole levy falls on claims. Each member sells
  one ten thousandth of all capital now, before the levy falls on claims, and eats it.

So `x_i ≥ l_i`, a part of all claims at least as large as the part of all work, is not enough for a group to hold on to its own rule. The test at one node (`gain_split`) takes the claims coming in as given. Along a path they are
chosen.

## Why

The levy on claims lowers the return at the next date by the levy's size over capital. At rest patience times the return is one. So a claim carried to that date is worth less than a unit, and selling a little
gains in the first order. What the household loses because `s` is above a half is small when `s` is near a half.

## Limits

- The gain is measured at prices that the voter takes as given. If all sell, prices move, and that isn't counted.
- It is about parts of claims just above the part of work. How far above is enough for the rule to keep itself is **OPEN**.
