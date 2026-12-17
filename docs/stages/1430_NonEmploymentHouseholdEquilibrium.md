# Stage 1430 — NonEmploymentHouseholdEquilibrium

# Non-employment household equilibrium (Stage 1430)

Roadmap 1417--1466, Milestone 23 (1427--1431), Stage 1430: establish
household consumption and saving equilibrium without employment
income. The household's wealth is its ownership share of profit;
demand is the Stage 250 Cobb--Douglas form.

**Results.**

* `budget_exhausted_without_wages`: expenditure at Cobb--Douglas
  demand exhausts ownership wealth exactly.
* `demand_proportional_to_share`: demand for each good is the
  ownership share of demand at full profit.
* `expenditure_saving_split`: splitting ownership income into a saved
  fraction and the rest exhausts income, both parts non-negative at a
  saving rate in `[0, 1]` and non-negative income.
* `assetless_consumes_nothing_NEGATIVE` (NEGATIVE): zero labour income
  and zero ownership give zero demand for every good, at any prices.
* `witness_concrete`: share `1/4` of profit `80` is wealth `20`;
  equal taste weights at prices `1` and `2` demand `10` and `5`,
  expenditure `20`.

**Supplied:** taste weights, prices, ownership share, profit, saving
rate.
**Derived:** budget exhaustion, share proportionality, the
consumption/saving split, the NEGATIVE and the witness arithmetic.

**Built on.** `OwnershipDistribution.cdDemand`, `cd_budget`,
`pure_capital_consumption`, `assetless_no_labour_zero` (Stage 250),
cited as proved there.

**Status: PARTIAL.** A one-period stated-demand household equilibrium
is proved as stated. Not yet joined: optimisation deriving the demand
form, intertemporal saving motive, price formation (1431), uncertainty,
subsistence constraints.

**Not claimed.** No claim that households optimise this way, that
prices take supplied values, or that ownership income suffices for
subsistence.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`HouseholdOptimalityBinding.binding_and_field_projections_at_supplied_equilibrium`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
