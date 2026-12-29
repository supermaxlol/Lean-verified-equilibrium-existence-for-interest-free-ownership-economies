# The locks survive foresight, for a small levy

Module: `CoreForesight.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

In `CoreBothKeep` two towns at rest each keep their own first rule when voters take prices and capital as given. Here voters foresee the whole path of capital, wages and returns that a change brings about, and plan rightly on that path.

## Which foresight

The motion is one change, for good, voted once at the first date from a settled rest. Everybody compares life on the true equilibrium path after the change with life at the rest they leave. Both a motion that moves the levy to the other side and a motion that changes the **voting rule itself** are tested.

## PROVED

At yearly numbers, for any levy up to 0.2% of output (`0 < lam ≤ 1 / 500`):

- `foresight_keeps_heads_rule`: in the town that votes by heads, a motion to switch to votes by claims fails. Under votes by claims every later levy vote puts the levy on work for ever, and in **every** such outcome both small owners lose over their lives. They are the majority, so the motion is defeated.
- `foresight_keeps_claims_rule`: in the town that votes by claims, a motion to switch to votes by heads fails. Under votes by heads every later levy vote puts the levy on claims for ever, and in **every** such outcome the first household (with 70% of claims and half of the work) loses over its life. Without it nobody has half of the claims, so the motion is defeated.
- `foresight_keeps_heads`, `foresight_keeps_claims`: a motion that moves the whole levy to the other side for good while keeping the voting rule also fails in both towns, with the same losers.
- `path_exists`: an equilibrium path after the change exists in each case, so the universal quantification over outcomes after the motion is non-vacuous.
- `foresight_below`, `foresight_above`: general conditions in `Steady` under which any household holding less (or more) than its share of the work loses over its life from moving the levy toward work (or toward claims), for a small levy.
- `account`, `by_parts`: exact decomposition of a household's period gain against its meal at rest, valued at rest prices.
- `never_above`, `never_below`: in a certain future, capital along an equilibrium path never crosses the new rest it moves toward, regardless of how claims are divided or whether some households run out of claims.

## NEGATIVE

- `below_needed_NEGATIVE`: in the town that votes by heads, the first household meets every condition of `foresight_below` except one: it holds more than its share of the work (`7/10 > 1/2`). Under the same motion and the same foresight it gains over its life rather than losing.

## What is old here

Votes over taxes with foresight are an old subject, and that a tax on capital falls on wages in the long run is Judd (1985) and Chamley (1986). What is added here is that both voting constitutions keep themselves under full foresight of the resulting equilibrium paths.

## Limits

- **One vote on the rule.** Every subsequent vote on the levy is foreseen, but later votes on the **voting rule itself** are not in this file (a majority might otherwise weigh changing now and undoing later; that is addressed next).
- **The two rests are not compared here.** At a 1% levy `CoreLockCost.heads_keep_costs_NEGATIVE` proves that the majority eats less at the rest it keeps than at the other rest.
- **A small levy (`≤ 0.2%`).** At a 1% levy numerical solutions point the same way, without a Lean proof yet.
- A certain future, financing open, one patience and one curvature across households, and plentiful compute that does not wear out along the path. Real shocks stay **OPEN**.
- Individual households take aggregate prices as given when choosing their own saving.
- `never_above` and `never_below` keep capital on one side of the new rest without proving convergence to it.
