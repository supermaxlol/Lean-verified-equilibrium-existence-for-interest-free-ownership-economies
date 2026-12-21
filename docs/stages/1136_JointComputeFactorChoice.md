# Stage 1136: JointComputeFactorChoice (choosing hardware, energy, cooling and network together)

File: [`formal/JointComputeFactorChoice.lean`](../../formal/JointComputeFactorChoice.lean) (8 audited declarations; imports `GridCapacityInvestment`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PROVED**. Stated minimum technology, given input prices and demand cap. No bottleneck rent result is proved.

**Results.**

* Setting: inputs `k` with requirements `a_k > 0` per unit of compute and prices `q_k ≥ 0` (for a capacity, its holding cost). A plan `(Q, X)` is feasible when `a_k Q ≤ X_k` for every input, Stage 205's `min` technology. Demand caps output at `D`. Unit cost `c = Σ q_k a_k`.
* `cost_bound`: a feasible plan costs at least `cQ`.
* `joint_optimal`, `joint_unique`: when `c ≤ p` the plan `Q = D`, `X_k = a_k D` maximises profit; when every price is positive and `c < p` it is the only optimal plan, with no input left idle.
* `no_production` (NEGATIVE): when `p ≤ c`, producing nothing is optimal.
* `nonbinding_no_return` (NEGATIVE): adding `ε` to an input while another input binds leaves the largest feasible output unchanged and costs `q_k0 ε`. A non-binding input has zero marginal product.
* `long_run_price`: the market price is `c` and output `M/c` (Stage 1133). At the optimum every input binds, so no bottleneck rent result is proved.

* `joint_optimal_witness`: witness applying `joint_optimal` by name at `a = (1, 2)`, `q = (1, 1)` (unit cost `3`), `p = 5`, `D = 2`, plan `Q = 1`, `X = (1, 2)`, profits `2` against optimal `4`; `joint_optimal_NEGATIVE_dropping_hc` (NEGATIVE) is the same model at `p = 2`, dropping the single named hypothesis `hc : unitCost q a ≤ p`: profits are `-1` against `-2`, so the optimality conclusion fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1125 (`hardware_optimal`), Stage 1133 (`long_run_iff`), Stage 1134 (energy at unit cost), Stage 1135 (`slack_free`, `unique_bottleneck`), Stage 205 (the `min` technology).


## Not claimed

Substitution between inputs. Any number about real data centres.
