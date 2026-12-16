# Stage 1439 — DistributionDemandStability

# Distribution and demand stability (Stage 1439)

Roadmap 1417--1466, Milestone 25 (1437--1441), Stage 1439: characterise
demand stability under alternative ownership distributions. Two groups
hold stated shares of a dividend pool and consume at stated, possibly
different, shares of their income. This is the layer where distribution
starts to matter for aggregate demand: with one common consumption
share it cannot (the ownership-neutrality leg of Stage 250), and with
different shares a transfer of ownership income between groups moves
demand by exactly the share difference times the transfer. Stability is
stated as a bound: no redistribution of a stated size can move demand
by more than the share gap times that size.

**Results.**

* `demand_formula`: aggregate consumption is the share-weighted sum of
  the two groups' dividend incomes.
* `equal_shares_neutral`: at a common consumption share, aggregate
  consumption is that share of the whole pool, whatever the split --
  distribution is demand-neutral, matching the landed neutrality leg.
* `transfer_effect`: moving a stated amount of dividend income from
  group two to group one changes aggregate consumption by exactly the
  consumption-share difference times the amount moved.
* `transfer_bound`: the absolute demand change from a transfer is at
  most the absolute share gap times the absolute transfer -- the
  stability bound.
* `concentrated_demand_lower`: if group one consumes at the higher
  share, shifting income toward group two strictly lowers demand.
* `distribution_demand_stability` (headline): neutrality at equal
  shares, the exact transfer effect and its bound jointly.
* `concentration_NEGATIVE` (NEGATIVE): pool `100`, shares `9/10` and
  `1/2`; an equal split gives consumption `70`, full concentration on
  the low-share group gives `50`. The same pool, the same technology,
  demand short by `20` purely through distribution.
* `neutrality_boundary_NEGATIVE` (NEGATIVE): at equal shares `3/5`, an
  equal split and full concentration both give consumption `60` on a
  pool of `100`. Distribution does not always matter; it matters
  exactly through unequal consumption shares, and claiming otherwise in
  either direction is false in this layer.
* `witness_concrete`: pool `100` split `60`/`40`, shares `9/10` and
  `1/2`: consumption `74`; moving `10` to group one raises it by `4`
  to `78`, inside the bound `4`.

**Supplied:** the dividend pool, the two income amounts and the two
consumption shares. No reason for the shares to differ, and no dynamics
of the split, is supplied in this layer.
**Derived:** aggregate consumption, neutrality at equal shares, the
exact transfer effect, its stability bound, the concentration
comparison and both NEGATIVEs.

**Built on.** `OwnershipDistribution` (Stage 250),
`AutomationOwnership` (Stage 251), cited as proved there, not
re-derived. Stages 1437--1438 are prose-cited only; stages are integrated.

**Status: PARTIAL.** The two-group, stated-share stability arithmetic is
complete as stated. Not yet joined: many groups, endogenous consumption
shares, saving and wealth dynamics, price responses to demand shifts,
and the ownership dynamics of Stages 1432--1436.

**Not claimed.** No claim that any real group consumes at these shares,
that redistribution raises demand in fact, or that concentration caused
any observed shortfall. No number about any real household or economy.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`OwnershipDistribution.aggregate_demand_ownership_neutral`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
