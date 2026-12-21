# Stage 1132: StochasticOwnerWorkerGE (the owner and worker economy under productivity shocks)

File: [`formal/StochasticOwnerWorkerGE.lean`](../../formal/StochasticOwnerWorkerGE.lean) (10 audited declarations; imports `EndogenousStationaryGE`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. PROVED for full depreciation and log utility along every history. Partial depreciation with workers under shocks is OPEN (Stage 1123 covers owners alone).

**Results.**

* Setting: productivity `Z(h_t)` along any history `h`, capital on Stage 1108's path `K_{t+1} = α β Z(h_t) K_t^α`, households with labour and capital as in Stage 1130, log utility, full depreciation.
* `rent_eq`, `wage_eq`: the return and the wage are the marginal products at the realised shock.
* `boundary`: along every history, `β R_{t+1} w_t = w_{t+1}` holds with equality whatever the next shock. The worker's Euler equation holds state by state.
* `each_optimal`: along every history, every household's plan is optimal among all no-borrowing plans, even plans that know the whole history. So it is optimal in expectation under any probability on histories.
* `capital_clears`, `goods_clear`, `incomes_exhaust`: markets clear at every date of every history.
* `wage_risk` (NEGATIVE): a household with labour and no capital consumes its wage. Two histories that agree before date `t` and differ in the shock at `t` give it different consumption. Ownership as given shares no wage risk.
* `each_optimal_witness`: witness applying `each_optimal` by name at productivity `Z = ![2, 3]`, history `fun _ => 0`, `α = β = 1 / 2`, `K0 = 1`, households with labour `![1, 0]` and initial capital `![0, 1]`, for the worker's own plan at `n = 1`; `each_optimal_NEGATIVE_dropping_hβ1` (NEGATIVE) is the same model with `β = 2`, dropping the single named hypothesis `hβ1 : β < 1`: the worker's own plan is still admissible, its one-period gain over itself is `0`, and the optimality bound is `-2`, so the `each_optimal` conclusion fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1129 (`WorkerCapital`), Stage 1130 (`Households`), Stage 1108 (`StochasticProduction.path`, `path_pos`), Stage 1118 (`α β` optimal for owners under shocks), Stage 966 (`FactorPrices`), `EnterpriseInvest.rent_mul`, `wage_mul`.


## Not claimed

Partial depreciation with workers under shocks (OPEN; Stage 1123 covers owners alone). Insurance between households. A stationary law for capital.
