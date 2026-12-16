# Stage 1438 — OwnershipIncomeAndMarketClearing

# Ownership income and market clearing (Stage 1438)

Roadmap 1417--1466, Milestone 25 (1437--1441), Stage 1438: connect
dividends, household purchasing power and goods-market clearing. Stage
1437 derived aggregate demand from non-wage income; here a price and a
physical supply enter. Households spend a stated share of dividend,
rent and transfer income at a stated price, investment demand is stated
in units, and clearing is the equality of unit demand with supply. The
derived content is the exact dividend pool that clearing requires, the
sign of excess demand away from it, and the fact that a higher price
shrinks the real value of a fixed nominal dividend pool rather than
creating purchasing power.

**Results.**

* `clearing_iff_dividend`: at positive consumption share, clearing holds
  exactly when the dividend pool equals the stated required pool --
  price times supply less investment, divided by the consumption share,
  less rent and transfers.
* `excess_demand_sign`: excess demand is positive exactly when the
  dividend pool exceeds the required pool, and negative exactly when it
  falls short, at positive price and consumption share.
* `price_erodes_fixed_pool`: doubling the price halves the real
  consumption a fixed nominal non-wage pool commands.
* `ownership_income_and_market_clearing` (headline): unit demand,
  excess demand and the clearing equivalence jointly.
* `unowned_supply_NEGATIVE` (NEGATIVE): supply `100` at price `1`,
  investment `20`, no dividend, rent or transfer pool: excess demand
  `-80`. Goods exist; claims on them do not.
* `price_rise_NEGATIVE` (NEGATIVE): a nominal pool of `80` consumed in
  full commands `80` units at price `1` and `40` at price `2`. A price
  rise is not an income policy.
* `witness_concrete`: price `2`, supply `50`, dividends `60`, rent `10`,
  transfers `10`, consumption share `3/4`, investment `20` units:
  consumption `30` units, unit demand `50`, excess demand `0`, required
  dividend pool `60`. The witness clears at its stated dividend pool.

**Supplied:** price, physical supply, dividend, rent and transfer
pools, consumption share and unit investment demand. No price-formation
process, supply function or firm behaviour is supplied.
**Derived:** real consumption, unit demand, excess demand, the required
dividend pool, the clearing equivalence and both NEGATIVEs.

**Built on.** `OwnershipDistribution` (Stage 250),
`AutomationOwnership` (Stage 251), cited as proved there, not
re-derived. Stage 1437 is prose-cited only; the stages are integrated.

**Status: PARTIAL.** The one-good clearing arithmetic at a stated price
is complete as stated. Not yet joined: endogenous price formation,
many goods, firm supply decisions, heterogeneous consumption shares
(1439), liquidity timing (1440) and joint equilibrium (1441).

**Not claimed.** No claim that markets clear in fact, that prices adjust
to clear them, that the required dividend pool is attainable from any
ownership structure, or about any real market.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`OwnershipDistribution.clearing_ownership_neutral`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
