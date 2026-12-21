# Stage 1139: OWRVUpkeepBridge (bridge to the OWRV library: upkeep of a compute project)

File: [`formal/OWRVUpkeepBridge.lean`](../../formal/OWRVUpkeepBridge.lean) (9 audited declarations; imports `OpenWorldRecursiveViability.Resources.CapacityCost`, `HardwareObsolescenceShocks`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PROVED**. Linear one project bridge model only.

**Results.**

* The OWRV library (`OpenWorldRecursiveViabilityLib`, MIT, same author, pinned at commit 3551b64) is now a Lake dependency. Its `CapacityCost` model is `e' = (1 - η) e + v - u`, `R' = R + g - κ|u|`, viable while `|e| ≤ X` and `R ≥ 0`.
* `projectSys` reads it as a compute project: `e` the hardware gap, `v = δB` the capacity lost each period, `u` the replacement bought (at most `r`), `κ = q` the hardware price, `g` the rent, `R` the cash reserve, `η = 0`. The reading is a definition, so nothing about the mapping is assumed.
* `sustainable_iff`: the project can keep its capacity in band forever, from some start, exactly when `δB ≤ r` and `q δB ≤ g` (OWRV `kern_nonempty_iff`).
* `competitive_sustainable`, `owners_surplus`: at Stage 1125's competitive rent `q(δh + ρ)B` the project is sustainable when `δh B ≤ r`, and the surplus over upkeep is `q ρ B`, the owners' return.
* `obsolete_unsustainable` (NEGATIVE): after Stage 1138's shock, when net rent per unit `c' - u` falls below `q δh`, no start is sustainable. A reserve only delays the end.
* `shock_in_value`: that shock is the same as Stage 1138's used value falling below `q δh/(δh + ρ)`.
* `composition_competitive_value`: at the competitive price, the project is sustainable, Stage 1138 values a unit at exactly `q`, Stage 1125 makes holding exactly `B` optimal, and the surplus over upkeep is `q ρ B`. All four share `q`, `δh`, `ρ` and `B`.
* `composition_obsolescence_shock`: after the shock, no start is sustainable, and Stage 1138's value formula, value bound and loss sign hold at the same parameters.

* `sustainable_iff_witness`: witness applying `sustainable_iff` by name at `q = 2`, `δB = 3`, `r = 4`, `X = 5`, `g = 10`, kernel nonempty; `sustainable_iff_NEGATIVE_dropping_hX` (NEGATIVE) is the same model with band `X = -1`, dropping the single named hypothesis `hX : 0 ≤ X`: feasibility and upkeep inequalities hold, yet no state is in the band, so the equivalence fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** OWRV `CapacityCost` (`costSys`, `kern_nonempty_iff`, applied in `sustainable_iff`), Stage 1138 (`HardwareObsolescenceShocks.V`, `value_before`, `capital_loss` and `loss_pos`, applied in the two composition theorems), and Stage 1125 (`ComputeInvestment.hardware_optimal`, applied in `composition_competitive_value`). OWRV `upkeep_necessary` and Stage 1138 `reserve_not_insurance` are not applied here.


## Not claimed

Anything from OWRV's empirical or simulation work. Uncertain shocks. Nonlinear decay.
