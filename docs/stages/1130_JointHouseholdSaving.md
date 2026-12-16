# Stage 1130: JointHouseholdSaving (owners and workers saving in one production economy)

File: [`formal/JointHouseholdSaving.lean`](../../formal/JointHouseholdSaving.lean) (8 audited declarations; imports `WorkerCapital`, `StochasticProduction`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Log utility, one discount factor and full depreciation. Household structure is supplied. Capital path is defined by recursion.

**Results.**

* Setting: Cobb-Douglas output `Y_t = A K_t^α` with one unit of labour, households with labour `ℓ_i ≥ 0` (adding up to 1) and capital `k_i ≥ 0` (adding up to `K_0`), log utility, one discount `β`, full depreciation, `K_{t+1} = α β A K_t^α`.
* `rent_eq`, `wage_eq`: the return and the wage are the marginal products of capital and labour (Stage 966's `FactorPrices`).
* `each_optimal`: every household's plan is optimal among its no-borrowing plans at these prices.
* `capital_clears`, `goods_clear`, `incomes_exhaust`: capital adds up to `K_t`, consumption plus next date's capital is output, and incomes add up to output, at every date.
* `equilibrium`: all of these at once. At prices from the defined capital path, households satisfy the gain bound and clearing identities hold.
* `worker_owns_nothing` (NEGATIVE): a household that starts with labour and no capital owns no capital at any date.

**Built on.** Stage 1129 (`WorkerCapital`), Stage 1124 (`WorkerSaving`), Stage 1116 (`OwnerTransition`), Stage 966 (`FactorPrices`), `EnterpriseInvest.rent_mul`, `wage_mul`, Stages 1108 and 1118 (saving share `α β`).


## Not claimed

Partial depreciation. Different discount factors. Labour choice. Convergence to the stationary state (Stage 1131).
