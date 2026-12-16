# Stage 1431 — PostWageFiniteEquilibrium

# Post-wage finite equilibrium (Stage 1431)

Roadmap 1417--1466, Milestone 23 (1427--1431), Stage 1431: assemble
autonomous production (supplied profit), ownership-based income,
household demand and market clearing in one finite economy. This is
the Milestone 23 stopping point, stated honestly: clearing is proved
at supplied prices with supply defined as aggregate demand; existence
of clearing prices is not proved here.

**Results.**

* `aggregate_expenditure_eq_profit`: total household expenditure at
  zero labour income equals profit exactly when shares sum to one.
* `clearing_at_supplied_prices`: with supply set to aggregate demand,
  every goods market clears at the supplied prices.
* `household_budget`: each household's expenditure equals its
  ownership share of profit.
* `zero_profit_zero_demand_NEGATIVE` (NEGATIVE): zero profit gives
  zero aggregate demand for every good however ownership is spread;
  claims on nothing are nothing.
* `assetless_household_excluded_NEGATIVE` (NEGATIVE): an assetless
  household demands nothing even in a clearing economy with positive
  profit; clearing does not imply inclusion.
* `witness_concrete`: shares `1/4`, `3/4`, profit `100`, one good at
  price `1`: demands `25` and `75`, total expenditure `100`.

**Supplied:** shares, profit, taste weights, prices, supply (defined
as aggregate demand for the clearing statement).
**Derived:** aggregate expenditure identity, clearing, household
budgets, both NEGATIVEs and the witness arithmetic.

**Built on.** `OwnershipDistribution.cd_budget`, `total_wealth`,
`assetless_no_labour_zero` (Stage 250) and `AutomationOwnership`
(Stage 251), cited as proved there. Stages 1427--1430 are the prose
predecessors in this milestone, not imported.

**Status: PARTIAL.** A finite post-wage economy at supplied prices is
assembled and proved as stated. Not yet joined: price existence,
production deriving profit (Milestones 21--22), dynamics and capital
reproduction, money and settlement.

**Not claimed.** No claim that clearing prices exist, that profit is
produced autonomously, or that clearing includes every household.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`FiniteHorizonEndogenousExistence.kernelAt_iff_exists_equilibrium`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
