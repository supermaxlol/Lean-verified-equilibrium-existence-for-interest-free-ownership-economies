# Stage 1437 — PostWageAggregateDemand

# Post-wage aggregate demand (Stage 1437)

Roadmap 1417--1466, Milestone 25 (1437--1441), Stage 1437: derive
aggregate consumption and investment from non-wage household income.
Wages are set to zero in this layer by construction, not by an empirical
claim: household income is dividends plus rent plus transfers, a stated
share of that income is consumed, and a stated share of output is
invested. The question answered here is purely conditional arithmetic:
given those pools and shares, what is aggregate demand, when does it
equal output, and when must it fall short? Falling wages are not assumed
to collapse demand, and positive output is not assumed to create demand;
both directions are derived from the budget identity, and the shortfall
case is exhibited as a NEGATIVE.

**Results.**

* `demand_decomposition`: aggregate demand is consumption out of
  non-wage income plus investment, with consumption itself the stated
  share of dividends, rent and transfers.
* `demand_gap_formula`: output less demand equals output less investment
  less consumption out of non-wage income, so the gap is zero exactly
  when consumption plus investment equals output.
* `positive_demand_without_wages`: a positive dividend pool consumed at
  a positive share, with non-negative rent, transfers and investment,
  gives strictly positive aggregate demand at zero wages.
* `shortfall_when_shares_small`: if consumption and investment shares
  applied to pools no larger than output sum to less than output, demand
  falls short of output.
* `post_wage_aggregate_demand` (headline): zero-wage income, its
  consumption, aggregate demand and the demand gap take their stated
  forms jointly.
* `no_ownership_pool_NEGATIVE` (NEGATIVE): output `100` with dividend,
  rent and transfer pools all zero and investment share `1/5` gives
  demand `20` and gap `80`. Positive automated output alone does not
  create household purchasing power.
* `small_pool_NEGATIVE` (NEGATIVE): a dividend pool of `10` consumed at
  share `4/5` with investment `20` against output `100` leaves gap `72`.
  Some ownership income is not enough ownership income.
* `witness_concrete`: output `100`, dividends `60`, rent `10`,
  transfers `10`, consumption share `3/4`, investment share `2/5`:
  non-wage income `80`, consumption `60`, investment `40`, demand `100`,
  gap `0`. The witness clears exactly, at zero wages.

**Supplied:** output, the dividend, rent and transfer pools, and the
consumption and investment shares. No production function, price,
household heterogeneity or saving motive is supplied in this layer.
**Derived:** non-wage income, consumption, investment, aggregate demand,
the demand gap, its zero and shortfall conditions, and both NEGATIVEs.

**Built on.** `AutomationOwnership` (Stage 251),
`OwnershipDistribution` (Stage 250), cited as proved there, not
re-derived. Neighbouring stages 1427--1436 are prose-cited only, not
imported; their stages are integrated and unintegrated.

**Status: PARTIAL.** The scalar zero-wage demand arithmetic is complete
as stated. Not yet joined: heterogeneous households and consumption
shares (1439), prices and market clearing (1438), liquidity and
settlement timing (1440), joint general equilibrium (1441), and any
derivation of the dividend pool from ownership of autonomous capital.

**Not claimed.** No claim that wages will vanish, that any real economy
has these pools or shares, that demand in fact clears or collapses, or
that the consumption share is behaviourally derived. No number about
any real country, firm or household.

**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`OwnershipDistribution.aggregate_demand_eq`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
