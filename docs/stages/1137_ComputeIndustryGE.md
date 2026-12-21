# Stage 1137: ComputeIndustryGE (one competitive compute industry)

File: [`formal/ComputeIndustryGE.lean`](../../formal/ComputeIndustryGE.lean) (9 audited declarations; imports `JointComputeFactorChoice`, `EndogenousStationaryGE`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. Buyer spending is given. Industry restrictions remain.

**Results.**

* Setting: inputs `k` with requirements `a_k > 0` and unit prices `q_k ≥ 0`, unit cost `c = Σ q_k a_k` (Stage 1136). Energy is one input, priced at `uE + f` by Stage 1134. Operators `j` serve demand shares `σ_j ≥ 0` that add up to 1. Buyers spend `M`.
* `operator_optimal`: at the price `c`, each operator's proportional plan for its share `σ_j M / c` maximises its profit (Stage 1136).
* `outputs_clear`, `inputs_clear`: operators' outputs add up to `M/c`, the quantity buyers take, and their use of each input adds up to `a_k M / c`.
* `zero_profits`: every operator earns zero profit. Returns go to the owners of the capacities at the rate `ρ` (Stages 1133, 1134).
* `energy_inside`: the energy market clears exactly at the price `uE + f` (Stage 1134).
* `rho_from_households`: at Stage 1131's stationary state the gross return is `1/β`, so the rate `ρ` in every holding cost equals `1/β - 1`, the households' own patience.
* `split_free` (NEGATIVE): every division of demand among operators gives the same prices and totals. The model does not pin how many operators there are or how large each one is.

* `outputs_clear_witness`: witness applying `outputs_clear` by name at `a = (1, 2)`, `q = (1, 1)` (unit cost `3`), `σ = (1/2, 1/2)`, `M = 12`, total output `4`; `outputs_clear_NEGATIVE_dropping_hσ` (NEGATIVE) is the same model with `σ = (1, 1)`, dropping the single named hypothesis `hσ : ∑ j, σ j = 1`: total output is `8`, not `4`, so the clearing conclusion fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1136 (`Feasible`, `profit`, `unitCost`, `joint_optimal`, `profit_prop`), Stage 1134 (`long_run_general`, `energyDemand`), Stage 1133 (`long_run_iff`), Stage 1131 (`stationary_return`), Stage 1125 (holding cost).


## Not claimed

Buyers' spending `M` is given here, not derived from household income (that is the job of the integrated stage). Long run, constant returns, one technology. Any number about real compute or energy markets.
