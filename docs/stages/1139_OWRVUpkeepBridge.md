# Stage 1139: OWRVUpkeepBridge (bridge to the OWRV library: upkeep of a compute project)

File: [`formal/OWRVUpkeepBridge.lean`](../../formal/OWRVUpkeepBridge.lean) (5 audited declarations; imports `OpenWorldRecursiveViability.Resources.CapacityCost`, `HardwareObsolescenceShocks`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PROVED**. Linear one project bridge model only.

**Results.**

* The OWRV library (`OpenWorldRecursiveViabilityLib`, MIT, same author, pinned at commit 3551b64) is now a Lake dependency. Its `CapacityCost` model is `e' = (1 - η) e + v - u`, `R' = R + g - κ|u|`, viable while `|e| ≤ X` and `R ≥ 0`.
* `projectSys` reads it as a compute project: `e` the hardware gap, `v = δB` the capacity lost each period, `u` the replacement bought (at most `r`), `κ = q` the hardware price, `g` the rent, `R` the cash reserve, `η = 0`. The reading is a definition, so nothing about the mapping is assumed.
* `sustainable_iff`: the project can keep its capacity in band forever, from some start, exactly when `δB ≤ r` and `q δB ≤ g` (OWRV `kern_nonempty_iff`).
* `competitive_sustainable`, `owners_surplus`: at Stage 1125's competitive rent `q(δh + ρ)B` the project is sustainable when `δh B ≤ r`, and the surplus over upkeep is `q ρ B`, the owners' return.
* `obsolete_unsustainable` (NEGATIVE): after Stage 1138's shock, when net rent per unit `c' - u` falls below `q δh`, no start is sustainable. A reserve only delays the end.
* `shock_in_value`: that shock is the same as Stage 1138's used value falling below `q δh/(δh + ρ)`.

**Built on.** OWRV `CapacityCost` (`costSys`, `kern_nonempty_iff`), Stage 1138 (`V`), Stage 1125 (holding cost).


## Not claimed

Anything from OWRV's empirical or simulation work. Uncertain shocks. Nonlinear decay.
