# Stage 1164 — Compute demand growth and capacity response

Module: `formal/ComputeDemandGrowthCapacity.lean`
Namespace: `ComputeDemandGrowthCapacity`
Status: **PARTIAL** (aligned to the formal header; no upgrade).
Backfill witness/NEGATIVE below are not compiled and no CI verdict
is in evidence for them.

Naming: the design name `LongRunComputeIndustryEquilibrium` was taken by
Stage 1163's stationary long-run equilibrium, so this stage uses the
distinct name `ComputeDemandGrowthCapacity`, reflecting its content:
demand growth and whether capacity tracks it.

## Question

Stage 1155 clears each date, Stage 1156 gives viability, Stage 1163 gives
the stationary long run. What happens when demand grows persistently —
does capacity track it, lag it, or fall behind, and at what price?

## Model

Abstract dated sequences: demand `D (t+1) = (1 + g) D t` at supplied
growth rate `g`; capacity on the Stage 1147 transition shape with constant
total outflow rate `δ`, `K (t+1) = (1 - δ) K t + I t`; investment at fixed
intensity `ι` per unit demand, `I t = ι * D t` (at instantiation Stage
1147's derived `inv`, so `ι` is derived spending per unit demand).

Supplied: `g`, `δ`, `ι` (or financeable bound `ιmax`), initial demand and
capacity, and for the price bridges a Stage 1155 `DynamicEq`.
Derived: ratio path and limit, utilisation limit, eventual slack/shortage,
price regime, required investment under growth, finance bound.

## Results (18 audited declarations)

- `demand_explicit`, `demand_pos`, `ratio_step`, `ratio_explicit`: ratio
  path in closed form,
  `K t / D t = ι / (δ + g) + ((1 - δ) / (1 + g))^t * (K 0 / D 0 - ι / (δ + g))`.
- `capacity_tracks`: ratio converges to `ι / (δ + g)` — replacement and
  growth enter symmetrically. `utilisation_limit`: utilisation converges
  to `(δ + g) / ι`.
- `eventual_slack_of_intensity_gt` / `eventual_shortage_of_intensity_lt`:
  intensity above `δ + g` eventually leaves slack; below, demand
  eventually goes unserved. Threshold is exactly replacement plus growth.
- `slack_price_of_demand_lt_capacity` / `full_price_and_rent`: dated price
  response from Stage 1155 `price_regimes` — slack prices at marginal
  cost; full dispatch prices at spending over capacity, at least marginal
  cost, aggregate rent is spending minus dispatch cost.
- `growth_raises_replacement`: growing the stock at rate `g` requires
  investment `(δ + g) K t`, strictly above Stage 1150 stationary
  replacement `δ K t` when `g > 0`.
- `stationary_recovers_1133`: `g = 0` gives ratio limit `ι / δ` and
  Stage 1133 `long_run_iff` by citation.
- `ratio_le_of_intensity_le`: ratio bound under a financeable intensity
  cap `ιmax`.
- `growth_outruns_finance` (NEGATIVE): intensity capped below `δ + g`
  implies capacity eventually falls short of demand at every later date.
  `outrun_margin_eventually`: the shortfall has a uniform positive margin,
  so Stage 1152 persistent-overload backlog divergence applies to the
  shifted schedule.

- `witness1164_capacity_tracks` — concrete witness (`δ = g = 1/2`,
  `ι = 2`, demand `(3/2)^t`, capacity `2*(3/2)^t`) applying
  `capacity_tracks` by name.
- `negative1164_dropping_hI` (NEGATIVE) — dropping named hypothesis
  `hI` (`∀ t, I t = ι * D t`): investment `0`, capacity `(1/2)^t`,
  ratio tends to `0`, not `2/(δ+g)`.

## Built on

Stage 1147 (transition shape, derived investment), Stage 1150 (`required`
replacement), Stage 1152 (`persistent_overload_diverges`, cited), Stage
1155 (`DynamicEq`, `price_regimes`, `clearing_identities`), Stage 1133
(`long_run_iff`), Stage 1163 (stationary long run extended, not
re-proved).

## Limits

Constant outflow rate and fixed investment intensity; time-varying
`δc t`, endogenous growth, and price-responsive intensity not claimed.
Price bridges select the regime of a given Stage 1155 equilibrium; they do
not construct one under growth. No number about a real economy is claimed.
