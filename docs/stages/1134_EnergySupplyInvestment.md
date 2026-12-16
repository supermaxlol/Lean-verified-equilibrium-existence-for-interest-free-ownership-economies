# Stage 1134: EnergySupplyInvestment (energy supply chosen by producers)

File: [`formal/EnergySupplyInvestment.lean`](../../formal/EnergySupplyInvestment.lean) (6 audited declarations; imports `ComputeDemandClearing`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Energy supply investment restrictions remain.

**Results.**

* Setting: a unit of compute needs `e` units of energy, a unit of hardware (cost `u`) and other inputs (cost `v`). Buyers spend `M`. Generation capacity is held at `uE = qE(δE + ρ) + m` (wear, patience, maintenance); fuel costs `f`. Energy demand comes from compute: `eM/(u + e pE + v)`.
* `long_run_general`: with constant returns and any positive demand, a market clears with profit-maximising producers exactly at price equal to unit cost and quantity equal to demand there.
* `two_markets`: energy and compute both clear exactly when `pE = uE + f`, `p = u + e pE + v`, `Q = M/p` and energy used is `eQ`. Both prices are derived.
* `energy_owners_earn_patience`: owners of generation earn exactly `ρ` on it.
* `energy_scarce`: with generation fixed at `G` and `eM > (u + v + ef)G`, energy clears at `pE = M/G - (u + v)/e > f` with all capacity used; compute output is `G/e`. `generation_pays_iff`: adding generation then pays exactly when that price beats `uE + f`.
* `extra_hardware_idle` (NEGATIVE): when energy binds, hardware beyond `G/e` adds no output and strictly lowers owners' value when it costs anything. Investing in an input that does not bind has no return.

**Built on.** Stage 1133 (`LongRunEq`, `long_run_iff`, `owners_earn_patience`), Stage 1125 (`value`, `hardware_optimal`), Stage 1126 (`cashFlow`, `owner_return`), Stage 1073 (replacement in the holding cost).


## Not claimed

Cooling and network still priced as given inputs (Stage 1135). One fuel price and one technology. Any number about real power systems.
