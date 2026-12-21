# Stage 1172: Household compute demand endogenous

Module: `formal/HouseholdComputeDemand.lean`
Namespace: `HouseholdComputeDemand`
Status: **PARTIAL** (10 audited declarations)

Stage 1146 supplied the taste share `θ` (header-only `θ ∈ [0, 1]`). This stage
derives it: a household with expenditure `e` maximises
`(1 - θ) * log g + θ * log c` subject to `g + p * c = e`, with `θ` now only a
preference weight. The constant spending share is recovered as a theorem at
every price, and quantity demand `c = θ * e / p` is price-elastic.

## Results

- `demand_derived` (headline): for `0 < θ < 1`, `p > 0`, `e > 0` the unique
  optimum is `g = (1 - θ) * e`, `c = θ * e / p`, spending `p * c = θ * e`.
  Proved from Stage 252's per-good comparison lemmas
  (`CobbDouglasDemand.term_le`, `term_lt`): the two-good Cobb–Douglas demand
  lemma already existed in the library, so nothing is re-derived.
- `aggregate_spending`: summed over Stage 1130 households at expenditure
  `con i` (positive consumption hypothesised; no `con_pos` lemma exists in
  Stage 1130), each bundle is optimal, aggregate spending is exactly Stage
  1146's `M t = θ * (1 - α * β) * Yp t` (`spending_derived` cited), and
  aggregate quantity demanded is `M t / p`.
- `demand_elasticity`: quantity demand falls strictly in price, spending
  invariant (log case).
- `theta_endogenous_share`: expenditure share `p * c / e = θ` derived; any
  observed share `s ∈ (0, 1)` is rationalised by `θ = s`: identification
  boundary stated openly.
- `corner_zero_taste`: at `θ = 0` the optimum is `g = e`, `c = 0`, aggregate
  demand and spending zero, recovering Stage 1146's `no_compute_demand` from
  optimisation rather than arithmetic.
- `corner_full_taste` (NEGATIVE boundary): at `θ = 1` no interior bundle is
  optimal; halving goods consumption always raises utility. Interior theory
  needs `θ < 1`, so `θ ∈ [0, 1]` stops being header-only.
- `spending_not_quantity` (NEGATIVE): same spending, quantities in the inverse
  price ratio; treating `M` as physical compute misstates quantity by that
  ratio.
- `clearing_quantity`: Stage 1133's long-run clearing quantity at unit cost
  `c` equals aggregate household quantity demanded at price `c`
  (`long_run_iff` cited). Stage 1133 took `M` as given; here `M` and the
  demand curve are both derived.

- `demand_derived_witness`: headline applied by name at `θ = 1 / 2`,
  `p = 2`, `e = 4`; `demand_derived_NEGATIVE_dropping_theta_lt_one`
  (NEGATIVE) is the same `p = 2`, `e = 4` with `θ = 1`, dropping only
  `hθ1 : θ < 1`: derived goods demand is `0`, so the headline bundle is
  not a `HouseholdDemand`. Backfill pair not compiled in this round; no
  CI verdict in evidence.

## Supplied vs derived

Supplied: preference weight `θ`, price `p`, Stage 1130 expenditure path.
Derived: goods/compute demand, expenditure share, aggregate `M t`, aggregate
quantity. Saving and labour remain Stage 1130's (log, full depreciation,
fixed labour, common `θ`).

## Built on

Stage 252 (`CobbDouglasDemand.term_le`, `term_lt`), Stage 1130 (`Households`,
`con`), Stage 1146 (`M`, `spending_derived`, `spending_pos`,
`no_compute_demand`), Stage 1133 (`LongRunEq`, `long_run_iff`). Firm demand
for compute as an input is Stage 1169, a different buyer; Stage 1174 adds
the two demands. No overlap with Stage 1171 (resource identity).

## Status and limits

PARTIAL: intratemporal demand derived and aggregated, but expenditure,
saving and labour are Stage 1130's and the price is supplied: clearing is
Stage 1174. No equilibrium is claimed.

Compile status: the witness/NEGATIVE backfill above is not compiled in
this round and has no CI verdict in evidence. Manifest, lakefile and
axiom-log entries follow CI confirmation.
