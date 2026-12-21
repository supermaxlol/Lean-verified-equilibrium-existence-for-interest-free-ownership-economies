# Stage 1163: LongRunComputeIndustryEquilibrium

**Status: PARTIAL** (aligned to the formal header; no upgrade).
Backfill witness/NEGATIVE below are not compiled and no CI verdict
is in evidence for them. Symmetric/boundary existence exact; asymmetric
existence with binding shared inputs conditional on Stage 1160's
shadow-price interface; spending `M` supplied; dynamic stability is
Stage 1162's boundary only. Not the Stage 1186 milestone, not general
equilibrium existence.

## What is proved

- `LongRunEq`: stationary representative: clearing at capacity (full
  regime, resolved by definition: zero economic profit with `u > 0`
  forces `p = c + u > c`, so capacity binds and capacity rent funds
  reproduction), replacement-exact additions, zero economic profit
  after holding/replacement charge `u`, no inactive operator facing
  price above full unit cost.
- `long_run_characterisation`: `p * Ktot = M`,
  `M = dispatchCost c cap + ∑ j, u j * cap j`,
  `∑ additions = δc * Ktot`. Spending is operating cost plus
  reproduction cost, nothing unexplained.
- `long_run_exists_symmetric`: identical operators, slack shared
  inputs, `p* = c + u`, `Ktot* = M / (c + u)`, any nonnegative split.
- `nash_gap_exact`: Stage 1161 finite-`n` Nash total falls short of
  `Ktot*` by exactly `M / (n * (c + u))`. No limit invoked; Stage 1161
  is not imported (integrated but not imported here; binding is OPEN in `formal/`), the gap is stated
  arithmetically against its formula.
- `long_run_aggregate_unique`: aggregates pinned, split free.
- `replacement_funded_in_long_run`: rent funds replacement/holding
  iff `p ≥ c + q * δc + holding`; at `p = c` the bill is unpaid
  (Stage 1155 `clearing_not_reproduction` in price form). Headline.
- `bottleneck_rent_survives_long_run` (NEGATIVE): positive shadow
  price on a shared input earns positive rent in Stage 1160 accounts
  while operators earn zero economic profit.
- `fixed_entry_cost_breaks_exact_zero_profit` (NEGATIVE): `F > 0`
  cannot be covered under exact zero economic profit; price band
  `p ≥ c + u + F / cap`.
- `binding_shared_input_no_long_run_NEGATIVE` (NEGATIVE): dropping
  shared-input slack `hX` blocks existence. The symmetric split needs
  dispatch `4`. The shared input allows `1`. No equilibrium exists.
- `cycles_around_long_run`: rest point of Stage 1162, convergence iff
  `|1 - δ - γ| < 1`, exact two-cycle at `γ = 2 - δ`.
- `recover_1133_1137`: `u = 0` recovers Stage 1133 `long_run_iff`.
- `composition_entry_and_zero_profits`: at that same price, Stage 1157 costless entry gives zero rent for every dispatch and owners earning `ρ`. Stage 1137 gives zero operator profit at the long-run price when unit cost equals `c₀`, and the split of output among operators is free at the same spending `M`.

- `witness1163_long_run_exists_symmetric` — concrete witness (one
  operator, `c₀ = 2`, `u₀ = 1`, `M = 12`, split `4`, slack input
  `10`) applying `long_run_exists_symmetric` by name.
- `negative1163_dropping_hX` (NEGATIVE) — dropping named hypothesis
  `hX`: split needs dispatch `4`, shared input allows `2`, no
  long-run equilibrium.

13 audited declarations, `#print axioms` each, no sorry/admit.

**Built on.** Stage 1155 (`ClearsAt`, used in `LongRunEq`), Stage 1157 (`ComputeOperatorEntryExit.costless_entry_recovers_1133`, applied in `composition_entry_and_zero_profits`), Stage 1160 (`TiedBottleneckRentAllocation.rent_accounting_identity`, applied in `bottleneck_rent_survives_long_run`), Stage 1162 (`ComputeCapacityCycles.stability_boundary` and `persistent_cycle`, applied in `cycles_around_long_run`), Stage 1133 (`ComputeDemandClearing.long_run_iff`, applied in `recover_1133_1137`), and Stage 1137 (`ComputeIndustryGE.zero_profits` and `split_free`, applied in `composition_entry_and_zero_profits`). Stage 1155 `stationary_equilibrium_exists` and `clearing_not_reproduction` are not applied here. Stage 1157 `EntryEq` is not applied here. Joining `LongRunEq` to the `EntryEq` active-set form is OPEN. Stage 1160 tied-split indeterminacy is not applied here.

## Supplied vs derived

Supplied: `M`, `c j`, `u j` (incl. `q`, `δc`, holding, entry-cost
convention), operator set, `X`, `a`. Derived: accounts, symmetric
existence, aggregate uniqueness, funded-replacement condition,
persistent bottleneck rent, fixed-cost band, cycle bridge, recovery.

## Not claimed

Welfare, household demand feedback (Waves 3–4), asymmetric existence
with binding inputs beyond the Stage 1160 interface, dated
stationarity re-proof (Stage 1155), dynamic stability beyond the
Stage 1162 boundary.

Compile status: backfill additions not compiled; no CI verdict in evidence.
