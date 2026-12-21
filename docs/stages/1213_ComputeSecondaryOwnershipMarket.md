# Stage 1213: ComputeSecondaryOwnershipMarket

**Status: PARTIAL.** One claim class, risk-neutral traders who agree
on value, supplied liquidity needs and market form. Multi-project
relative prices are Stage 1216.

## What this stage does

Existing ownership claims on compute capacity change hands in a
secondary market. This stage prices that market against Stage 1210's
risk-adjusted equity value, reconciles post-trade shares against
Stage 1148's asset register, gives the constant-function market
maker form of the same price, signs the liquidity discount, and
proves the primary/secondary funding distinction as accounting.

**Supplied:** pre-trade shares, trader cash and motives, market form
(auction or market maker), buyer cash, state prices and cash-flow
process behind Stage 1210 value. **Derived:** clearing price
condition, register conservation, fair-price no-gain, price anchor
and arbitrage bound, market maker marginal price, signed discount,
zero funding contribution of secondary volume.

## Results

- `secondary_clearing`: optimal clearing profile exists exactly at
  price equal to per-claim value (`SecondaryTrading.clearing_iff`);
  post-trade shares sum to pre-trade shares. Ownership moves, claims
  outstanding do not.
- `register_conserved`: post-trade shares exhaust Stage 1148
  register book value; owner cash flow splits by outflow cause
  (`claims_reconcile` at post-trade shares).
- `fair_price_no_gain`: at Stage 1210 per-claim value no trader
  gains or loses (`fair_no_gain`); signed gains sum to zero at any
  price over a clearing profile (`trade_sum_zero`).
- `primary_secondary_anchor`: fair primary issue keeps the
  secondary price at value (`fair_issue_keeps_price`,
  `law_one_price`); Stage 1210 fair issue price `V / N` gives zero
  subscriber gain, discounted issue gives strictly positive signed
  gain `n * (V - N * π) / (N + n)` (`issue_price_anchor`).
- `amm_form`: constant-function market maker buy rate equals sell
  rate and is positive; under strict convexity finite-trade sell
  rate < marginal rate < buy rate. Price impact signed; reserves
  are locked liquidity, market making is funded not free.
- `liquidity_discount`: forced seller facing buyer cash `B < v * u`
  transacts at `B / u < v`; discount `u * v - B` is a signed
  transfer to the liquid buyer, whose share rises.
- `patient_accumulation`: Stage 1181 `patient_concentration`
  restated as the secondary channel: most patient share monotone to
  one, less patient shares to zero.
- `round_trip_cost`: buy then resell nets `u * (p₂ - p₁)`; zero at
  one price, strictly negative under any spread. Churn creates no
  funding and no value.
- `secondary_creates_no_funding` (NEGATIVE, headline): aggregate
  cash paid by secondary traders is zero; Stage 1173 funding
  identity unchanged; no positive top-up to compute investment is
  funded by trading; gross volume unbounded (two traders swapping
  `t` units at any price) with funding contribution zero. Secondary
  volume funds nothing; only primary issuance puts cash into the
  firm.
- `price_signal_not_capacity` (NEGATIVE): with no saving and no
  retained cash, funded compute investment is zero at every price
  above replacement cost; next-period compute capital is the
  depreciated stock. Signal without subscription response leaves
  capacity unchanged.

- Backfill witness/NEGATIVE (added in this round, not compiled here;
  CI confirmation pending): `secondary_creates_no_funding_witness`
  applies `secondary_creates_no_funding` by name to a one-trader market
  (share `1`, net trade `0`, price `5`) against Stage 1173 funding
  (saving `3`, retained `1`, goods `1`, compute cash `3`), with
  `htrade` and the funding identity checked;
  `secondary_creates_no_funding_NEGATIVE_dropping_htrade` drops the
  named hypothesis `htrade` in the same market with net trade `1`,
  where aggregate cash paid is `5`, not zero. Status stays PARTIAL; no
  label upgrade. 15 declarations, each with `#print axioms`.

## Built on

`SecondaryTrading`, `OwnershipAMMAndConsensus`, Stage 1148
(`claims_reconcile`), Stage 1210 (`equityValue`,
`issue_price_anchor`), Stage 1173 (`Funding`, `no_external_funds`),
Stage 1181 (`sharePath`, `patient_concentration`).

## Corrections and deferred joins

Stage 1208 (primary subscription clearing) and Stage 1211
(liquidity stack) are not in `formal/`, so the anchor is stated
through Stage 1210's fair issue price plus the abstract
no-arbitrage issue price, and the forced-sale motive is supplied
rather than derived from a liquidity call. Design theorem 6's
round trip is proved directly from `SecondaryTrading.wealth`
(`SecondaryTrading.round_trip` is an issue-arbitrage statement, a
different result). AMM reserve opportunity cost is stated, not
priced; that leg belongs with Stage 1211.

## Not claimed

That secondary markets are useless: liquidity, rebalancing and
price discovery are real; the claim is only that they fund no
investment. Price formation under disagreement, inventory-risk
spreads, borrowing to buy claims, multi-project relative prices
(Stage 1216). Any number about a real economy.
