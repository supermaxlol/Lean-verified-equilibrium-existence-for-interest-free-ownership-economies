# Stage 1134: EnergySupplyInvestment (energy supply chosen by producers)

File: [`formal/EnergySupplyInvestment.lean`](../../formal/EnergySupplyInvestment.lean) (8 audited declarations; imports `ComputeDemandClearing`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. Energy and compute prices are derived. Cooling and network are still priced as given inputs in `v` (Stage 1135). One fuel price, one technology.

**Results.**

* Setting: a unit of compute needs `e` units of energy, a unit of hardware (cost `u`) and other inputs (cost `v`). Buyers spend `M`. Generation capacity is held at `uE = qE(δE + ρ) + m` (wear, patience, maintenance); fuel costs `f`. Energy demand comes from compute: `eM/(u + e pE + v)`.
* `long_run_general`: with constant returns and any positive demand, a market clears with profit-maximising producers exactly at price equal to unit cost and quantity equal to demand there.
* `two_markets`: energy and compute both clear exactly when `pE = uE + f`, `p = u + e pE + v`, `Q = M/p` and energy used is `eQ`. Both prices are derived.
* `energy_owners_earn_patience`: owners of generation earn exactly `ρ` on it.
* `energy_scarce`: with generation fixed at `G` and `eM > (u + v + ef)G`, energy clears at `pE = M/G - (u + v)/e > f` with all capacity used; compute output is `G/e`. `generation_pays_iff`: adding generation then pays exactly when that price beats `uE + f`.
* `extra_hardware_idle` (NEGATIVE): when energy binds, hardware beyond `G/e` adds no output and strictly lowers owners' value when it costs anything. Investing in an input that does not bind has no return.
* `two_markets_witness`: witness applying `two_markets` by name at `e = 1`, `M = 12`, `u = 3`, `v = 1`, `uE = 1`, `f = 1`, so `pE = 2`, `p = 6`, `Q = 2`, `E = 2`; `two_markets_NEGATIVE_dropping_hc` (NEGATIVE) is the same model with `uE = -3`, dropping the single named hypothesis `hc : 0 < uE + f`: the price and quantity equations still hold at `pE = -2`, `p = 2`, `Q = 6`, `E = 6`, yet the energy market does not clear with profit-maximising producers, so the equivalence fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1133 (`LongRunEq`, `long_run_iff`, `owners_earn_patience`), Stage 1125 (`value`, `hardware_optimal`), Stage 1126 (`cashFlow`, `owner_return`), Stage 1073 (replacement in the holding cost).


## Not claimed

Cooling and network still priced as given inputs (Stage 1135). One fuel price and one technology. Any number about real power systems.
