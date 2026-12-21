# Stage 1160 — Tied bottleneck rent allocation

**Status: PARTIAL** (aligned to the formal header; no upgrade).
Backfill witness/NEGATIVE below are not compiled and no CI verdict
is in evidence for them.

## What this stage does

Stage 1135 proved one strict bottleneck takes all spending
(`unique_bottleneck`) and left ties open. Stage 1154 proved shadow
prices suffice for optimal dispatch (`shadow_price_sufficient`) and
named existence as LP strong duality not in the programme. This stage
characterises the tied case exactly, pins total rent while proving the
split unpinned, proves shadow-price existence in the aggregate
unit-requirement case, carries the general case as the named interface
`ShadowPriceExistence`, and splits threshold revenue into dispatch
cost, shared-input rent and operator capacity rent.

## Results (10 audited declarations)

- `tied_equilibria_characterised` — equilibrium input prices are
  exactly the simplex `{w ≥ 0 : supp w ⊆ TieSet X Q₀, ∑ w = M / Q₀}`;
  output `Q₀` and price `M / Q₀` pinned. Singleton tie set recovers
  Stage 1135 `unique_bottleneck`/`exists_equilibrium` by citation.
- `tied_rent_total_pinned` — total input rent is `M`, each rent in
  `[0, M]`, rent shares sum to one.
- `tied_split_not_pinned` (NEGATIVE) — two tied inputs: all-rent-to-
  either equilibria at identical price/output, plus the full convex
  continuum. Clearing does not decide between tied owners; allocation
  is institutional, not a market implication.
- `shadow_prices_exist_aggregate` — aggregate unit-requirement case:
  tied equilibrium prices are shadow prices; optimality cited from
  Stage 1154 `shadow_price_sufficient`.
- `optimal_iff_shadow_prices` — under the named
  `ShadowPriceExistence` interface, cost-minimal iff dual-feasible
  shadow prices exist; sufficiency cited, not re-proved.
- `rent_accounting_identity` — `λ * D = dispatchCost c x +
  ∑ k, μ k * X k + ∑ j, ν j * cap j`; shared-input rent ≤ threshold
  revenue minus dispatch cost, equality iff no capacity rent. Only
  capacity rent can fund operator replacement.
- `shadow_price_support_tied` — positive shadow price only where the
  input binds (dispatch form of Stage 1135 `slack_free`).
- `tied_expansion_value_zero` (NEGATIVE) — expanding one tied input
  alone changes neither output, price nor total rent, despite
  equilibria paying it positively; joint expansion pays. Stage 1135
  `bottleneck_pays_iff` does not extend to ties. Tied grid/cooling
  capacity must expand jointly or not at all.

- `witness1160_tied_rent_total_pinned` — concrete witness (two tied
  inputs capacity `2`, spending `6`, prices `3/2`) applying
  `tied_rent_total_pinned` by name.
- `negative1160_dropping_hmin_exists` (NEGATIVE) — dropping named
  hypothesis `hmin'` (`∃ k, X k = Q₀`): capacities `3`, `Q₀ = 2`,
  equilibrium output `3 ≠ 2`.

Definitions: `TieSet`, `ShadowPrices`, `capacityRent`,
`ShadowPriceExistence`.

## Supplied versus derived

Supplied: capacities, requirements, costs, demand/spending; general
duality behind `ShadowPriceExistence`. Derived: tied simplex, pinned
total, unpinned split, aggregate shadow prices, rent decomposition,
zero unilateral expansion value.

## Not claimed

General LP strong duality (named interface only — the design's
separation/value-function route via `PriceSeparation` was not taken,
to avoid the full-Mathlib import and separation bookkeeping; label
PARTIAL either way per design), a rent-allocation rule, rationing
(1159), capacity choice (1161/1163), the grid/cooling instantiation
lemma (design theorem 8, dropped rather than padded), real numbers.
