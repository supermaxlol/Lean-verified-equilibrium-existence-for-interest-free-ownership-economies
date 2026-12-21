# Stage 1135: GridCapacityInvestment (grid, cooling and network capacity: who earns the bottleneck rent)

File: [`formal/GridCapacityInvestment.lean`](../../formal/GridCapacityInvestment.lean) (10 audited declarations; imports `EnergySupplyInvestment`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. Short run at given capacities.

**Results.**

* Setting: inputs (hardware, energy, grid, cooling, network), each a capacity `X_k > 0` held by its own owners, measured so a unit of compute needs one unit of each. Input prices `w_k ≥ 0`. Compute firms have constant returns; buyers spend `M`. Input markets clear: use is at most capacity, and an input with unused capacity has price zero.
* `zero_profit`: the price of compute is the sum of input prices.
* `bottleneck`: some capacity binds, and output is the smallest capacity.
* `slack_free`: an input with unused capacity has price zero; its owners earn nothing. Adding capacity where it does not bind has no return.
* `slack_input_takes_rent_NEGATIVE` (NEGATIVE): with every other `ShortRun` field kept and complementary slackness dropped, a slack input takes half of spending and the strict bottleneck does not take all of it. Complementary slackness cannot be dropped.
* `unique_bottleneck`, `exists_equilibrium`: when one input has strictly the smallest capacity, its owners receive all spending `M`, the others earn nothing, and the price of compute is `M / X_k0`; this allocation is an equilibrium.
* `bottleneck_pays_iff`: adding bottleneck capacity pays exactly when `M / X_k0` beats its holding cost.
* `composition_bottleneck_markets`: at a strict bottleneck, the same price and quantity clear Stage 1134's general market, form Stage 1133's short-run equilibrium with the bottleneck as the fixed stock, and make the bottleneck capacity Stage 1125's optimal holding when its holding cost is below the bottleneck price.

* `unique_bottleneck_witness`: witness applying `unique_bottleneck` by name at capacities `1, 2`, `M = 4`, `p = 4`, `Q = 1`, `w = (4, 0)`; `unique_bottleneck_NEGATIVE_dropping_hk0` (NEGATIVE) is the same model with tied capacities `1, 1` and `w = (2, 2)`, dropping the single named hypothesis `hk0` (strict bottleneck): `hM` and every `ShortRun` field hold, yet the rent is split and the bottleneck conclusion fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1134 (`EnergySupplyInvestment.long_run_general`), Stage 1133 (`ComputeDemandClearing.ShortRunEq` and `short_run_full`), and Stage 1125 (`ComputeInvestment.hardware_optimal`). All three are applied in `composition_bottleneck_markets` at the strict bottleneck. Stage 205 is not imported or applied here. Its `min` of inputs is context only.


## Not claimed

Long-run choice of all capacities (Stage 1136). The split of the rent between tied bottlenecks. Any number about real grids, cooling or networks.

## Batch F hollow audit

PARTIAL. Short-run equilibrium is constructed for a strict bottleneck. Other results assume a supplied ShortRun record, including clearing and complementary slackness. Long-run capacity choice is OPEN here. Slack free first conjunct is a supplied ShortRun field projection. It is a plain lemma, not a result.
