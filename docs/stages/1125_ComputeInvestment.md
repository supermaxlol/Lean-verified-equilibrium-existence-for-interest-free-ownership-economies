# Stage 1125: ComputeInvestment (owners choose compute hardware)

File: [`formal/ComputeInvestment.lean`](../../formal/ComputeInvestment.lean) (9 audited declarations; imports `EnergyComputeOwnership`, `CapacityReplacement`). The witness backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. Compute investment restrictions remain.

**Results.**

* `output_eq`, `cap_nonneg`: output is `min(hardware, B)`, where `B = min(energy / e, cooling, network, demand)` is the capacity fixed by every other input.
* `hardware_optimal`: with holding cost per unit `u = q (δh + ρ)` (price of hardware times wear plus obsolescence plus the owners' patience rate, no interest), if `0 ≤ u < p` then holding exactly `B` units maximises `p · min(h, B) - u h` over `h ≥ 0`, and when `u > 0` no other holding does as well. Owners match hardware to the binding input.
* `no_investment` (NEGATIVE): if `p ≤ u`, no holding beats holding none.
* `threshold_iff`: investment pays exactly when `δh < p / q - ρ`. Faster obsolescence needs a higher price of compute.
* `reserve_keeps`, `reserve_converges`: a replacement reserve of `δh B` units each period keeps hardware at `B`, and from any start brings it to `B`.
* `demand_loss_shared`: if demand falls to `D' ≤ B`, receipts fall by `p (B - D')`, and owners with shares `α` bear the loss in proportion, with nothing left over.
* `hardware_optimal_witness`: witness applying `hardware_optimal` by name at price `p = 3`, holding cost `u = 1` and binding capacity `B = 2`, so holding exactly `2` units maximises value and no other nonnegative holding does as well. Backfill witness not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 205 (`EnergyComputeOwnership`: `Capacity`, `output`, `ownership_allocation_conservation`), Stage 1073 (`CapacityReplacement`: `K`, `replacement_holds`, `converges`), Stage 1120 (`ρ = 1/β - 1` at the stationary state).


## Not claimed

The price of compute, energy, cooling, network and demand are given. Energy supply is not chosen. Nothing about real data centres, chips or energy prices, and nothing about energy or compute as money.

Update (Stage 1133): Stage 1133 (ComputeDemandClearing) sets the price of compute by demand and cost. At that price owners earn exactly their patience rate.
