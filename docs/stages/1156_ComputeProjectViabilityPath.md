# Stage 1156: ComputeProjectViabilityPath


Status: **PARTIAL**. Viability takes a supplied dynamic equilibrium with supplied clearing and solvency fields. A viable path is not derived from primitives.
**Status: PARTIAL.** Wave 1 close; the v2.31 release gate (joint import,
axiom audit, full-library build, manifest) follows this stage.

## What it proves

Viability of one compute operator over a horizon `T` is defined as four
legs: the market clears at every date before `T`, capacity stays at or
above a supplied floor `B`, the Stage 1149 budget is solvent, and the
replacement reserve stays an earmarking inside cash.

- `viable_mono`: viability is downward closed in the horizon.
- `viable_iff_cumulative` (headline): viability is clearing plus two
  cumulative inequalities: cumulative replacement shortfall (1150)
  against capacity slack `Kc 0 - B`, cumulative net cash flow (1149)
  against opening cash, plus reserve integrity.
- `viable_financeable`: a viable horizon has an exact subscription
  price: Stage 1140's buffer criterion on the itemised net path.
- `replacement_funded_of_viable`: cumulative capex is `q` times
  cumulative investment, cumulative investment is at least cumulative
  required less capacity slack, and the spend is covered by opening cash
  plus cumulative inflows with finance-in explicit.
- `constraints_independent`: each leg can bind alone (three explicit
  witnesses); no leg is redundant.
- `failure_date`: a first failure date at or before `T`, binding
  constraint named, no earlier date failing.
- `finite_reserve_negative_upkeep` (NEGATIVE): permanently positive net
  upkeep (maintenance + required replacement + inputs + wages, net of
  receipts and resale) defeats every finite opening cash: invest at the
  requirement and cash fails, cut investment and capacity fails. The
  failure horizon satisfies `cash0 + q * (Kc 0 - B) < T * s`. A reserve
  delays the date; it does not change the sign.
- `constant_case_1139`: constant rates and net receipts: viability over
  every horizon forces `δ * B ≤ r` and `q * δ * B ≤ g`, the constant
  path `I t = δ * B` is viable when they hold, and the kernel form is
  Stage 1139 `sustainable_iff`. No dated kernel claim.
- `viable_iff_cumulative_witness`: headline `viable_iff_cumulative`
  applied by name at constant stock/floor `1`, zero investment and
  outflow rates, clearing every date, zero budget, horizon `1`.
- `viable_iff_cumulative_NEGATIVE_dropping_hKc` (NEGATIVE): same model
  with stock dropping `1` to `0` after date `0`, dropping only the named
  hypothesis `hKc`; every cumulative leg holds, viability fails.
- `viability_wave1`: for a Stage 1155 dynamic-equilibrium operator,
  clearing, solvency and market-pinned receipts/input costs/capex hold
  by construction, so viability is exactly capacity floor plus reserve
  integrity.

## Supplied versus derived

Supplied: outflow-rate paths, initial stock and capacity floor, hardware
price, budget lines and opening cash/reserve, the clearing path, purchase
cap and subscriptions in the boundary theorems. Derived: the viability
predicate and cumulative characterisation, subscription price,
replacement-funding identity, leg independence, first failure date,
finite-time failure under positive net upkeep, constant-case recovery.

## Imports

`DynamicOperatorMarketClearing` (1155), `ComputeReplacementPolicy`
(1150), `ComputeFirmBudgetPath` (1149), `ComputeProjectFinanceability`
(1140), `OWRVUpkeepBridge` (1139). Cited by name:
`shortfall_accounting`, `solvent_iff_cumulative`, `financeable_budget`,
`horizon_accounting`, `sustainable_iff`, `DynamicEq` fields. Nothing
from those stages is re-proved. The capacity path is abstract with the
1147 transition as hypothesis `hKc`, discharged by `stock_flow` at
instantiation.

## Limits / not claimed

Rates, floor, price and clearing path supplied or assumed; investment
not chosen (1163); finance-in explicit but exogenous (1207–1209);
receipts clearing-pinned, not evidence-recognised; entry/exit is 1157;
stochastic/system viability is 1192/1204. This is not the Stage 1186
reproduction milestone: households, goods production and endogenous
saving are absent. No real-economy number.

Backfill evidence: `viable_iff_cumulative_witness` and
`viable_iff_cumulative_NEGATIVE_dropping_hKc` added in this round
(11 audited declarations in the formal file, up from 9); not compiled
and no CI verdict in this evidence. Label aligned to the formal header
(**PARTIAL**), no mismatch, no upgrade.
