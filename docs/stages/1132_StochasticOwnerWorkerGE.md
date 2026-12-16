# Stage 1132: StochasticOwnerWorkerGE (the owner and worker economy under productivity shocks)

File: [`formal/StochasticOwnerWorkerGE.lean`](../../formal/StochasticOwnerWorkerGE.lean) (8 audited declarations; imports `EndogenousStationaryGE`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Full depreciation and log utility restrictions remain. Partial depreciation is OPEN.

**Results.**

* Setting: productivity `Z(h_t)` along any history `h`, capital on Stage 1108's path `K_{t+1} = α β Z(h_t) K_t^α`, households with labour and capital as in Stage 1130, log utility, full depreciation.
* `rent_eq`, `wage_eq`: the return and the wage are the marginal products at the realised shock.
* `boundary`: along every history, `β R_{t+1} w_t = w_{t+1}` holds with equality whatever the next shock. The worker's Euler equation holds state by state.
* `each_optimal`: along every history, every household's plan is optimal among all no-borrowing plans, even plans that know the whole history. So it is optimal in expectation under any probability on histories.
* `capital_clears`, `goods_clear`, `incomes_exhaust`: markets clear at every date of every history.
* `wage_risk` (NEGATIVE): a household with labour and no capital consumes its wage. Two histories that agree before date `t` and differ in the shock at `t` give it different consumption. Ownership as given shares no wage risk.

**Built on.** Stage 1129 (`WorkerCapital`), Stage 1130 (`Households`), Stage 1108 (`StochasticProduction.path`, `path_pos`), Stage 1118 (`α β` optimal for owners under shocks), Stage 966 (`FactorPrices`), `EnterpriseInvest.rent_mul`, `wage_mul`.


## Not claimed

Partial depreciation with workers under shocks (OPEN; Stage 1123 covers owners alone). Insurance between households. A stationary law for capital.
