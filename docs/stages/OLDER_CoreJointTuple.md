# One joint equilibrium with its parts derived

Module: `CoreJointTuple.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stages 1656, 1665, 1716, 1758 and 1781 look for one equilibrium in which nothing
is supplied that the economy should produce. Each names what it had to supply:
the start inside a viable set, the price of compute at unit cost, the share that
is saved, each household's saving fraction, incomes that are not wages, marginal
values, the rule for retained rent, and risk in a separate model. The complete
core was built later and beside them. This file reads one equilibrium of the core
as that joint tuple.

## Result

`joint_tuple_from_core` (**PROVED**): for any levy rule within its two limits, with
risk and no last date, one set of plans has all of this at every node.
- The complete loop: best plans, ballots that nobody can beat, accounts in which
  every use of output is named, and an institution that is paid for (`Complete`).
- The saving fraction of each household. Its level is fixed, not only its ratio
  to others (`Derived.level`). The share saved by all, and next shares of claims,
  follow from it.
- Income from claims, and its sum over households.
- The price of compute: unit cost where capacity is enough, and above it exactly
  where capacity is short. What compute earns is its part of output.
- Marginal values at every node, corners included, and claims that fade
  (`CoreMargins.Margins`).
- Capital and capacity in a band above zero from every start allowed. No viable
  set is asked for.

## Witness and NEGATIVE

- `joint_tuple_witness`: a yearly economy with chosen hours and a cut with chance
  `1/4` a year.
- `unit_cost_pin_NEGATIVE`: the leg `price = unit cost` of Stage 1656 fails in the
  core. In a yearly economy with no levy the first node's price is above unit cost
  in every vote equilibrium. So that tuple can't be the core's equilibrium there,
  and its price leg has to be replaced, not proved.

## What this closes, and what it does not

- It settles these named gaps of the older theorems: the supplied price, saving
  share, saving fractions, income from claims, ballot weights, and risk with
  partial wear.
- It settles these in part. The start: any first capital is allowed, but the
  institution has to be in order. Retained rent: its use is voted, within given
  ranges. One equilibrium of all of them: the levy rule and the voting rule stay
  given. Marginal values: one side only at closed nodes.
- It is a different model from Stage 1656, with a price of compute that can move.
  It does not make the old statement true, and the old label stays.
- A claim is one unit of capital, bought at the price of goods. Capital gains on
  claims are not modelled.
- The levy rule, patience, curvature, technology and the voting rule are given.
- Free entry, several sectors and a floor under contestability are elsewhere.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1656: the start inside a viable set, the share saved, the price of compute, and one equilibrium that carries all parts. Its price leg is refuted for the core, not proved.
- 1665 and 1716: saving fractions, income from claims, the rule for retained rent, and one household instead of many.
- 1728: the price of compute.
- 1758 R1 to R4 and R7, and 1781 R1 to R4 and R7: one path, the level of the saving fractions, risk with partial wear, and ballots weighed by derived shares.

The older statements and their labels are unchanged. This result stands beside them.
