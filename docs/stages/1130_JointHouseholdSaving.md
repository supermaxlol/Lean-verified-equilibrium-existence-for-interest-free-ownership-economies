# Stage 1130: JointHouseholdSaving (owners and workers saving in one production economy)

File: [`formal/JointHouseholdSaving.lean`](../../formal/JointHouseholdSaving.lean) (10 audited declarations; imports `WorkerCapital`, `StochasticProduction`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. Log utility, one discount factor and full depreciation. Household structure is supplied. Capital path is defined by recursion.

**Results.**

* Setting: Cobb-Douglas output `Y_t = A K_t^α` with one unit of labour, households with labour `ℓ_i ≥ 0` (adding up to 1) and capital `k_i ≥ 0` (adding up to `K_0`), log utility, one discount `β`, full depreciation, `K_{t+1} = α β A K_t^α`.
* `rent_eq`, `wage_eq`: the return and the wage are the marginal products of capital and labour (Stage 966's `FactorPrices`).
* `each_optimal`: every household's plan is optimal among its no-borrowing plans at these prices.
* `capital_clears`, `goods_clear`, `incomes_exhaust`: capital adds up to `K_t`, consumption plus next date's capital is output, and incomes add up to output, at every date.
* `equilibrium`: all of these at once. At prices from the defined capital path, households satisfy the gain bound and clearing identities hold.
* `worker_owns_nothing` (NEGATIVE): a household that starts with labour and no capital owns no capital at any date.
* `equilibrium_witness`: witness applying `equilibrium` by name at `A = 2`, `α = β = 1 / 2`, `K0 = 1`, two households with labour `![1, 0]` and initial capital `![0, 1]` (a worker who owns nothing and an owner with no labour); `equilibrium_NEGATIVE_dropping_hβ1` (NEGATIVE) is the same model with `β = 2`, dropping the single named hypothesis `hβ1 : β < 1`: the worker's own plan is admissible, its one-period gain over itself is `0`, and the equilibrium optimality bound is `-2`, so the `equilibrium` conclusion fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1129 (`WorkerCapital`), Stage 1124 (`WorkerSaving`), Stage 1116 (`OwnerTransition`), Stage 966 (`FactorPrices`), `EnterpriseInvest.rent_mul`, `wage_mul`, Stages 1108 and 1118 (saving share `α β`).


## Not claimed

Partial depreciation. Different discount factors. Labour choice. Convergence to the stationary state (Stage 1131).
