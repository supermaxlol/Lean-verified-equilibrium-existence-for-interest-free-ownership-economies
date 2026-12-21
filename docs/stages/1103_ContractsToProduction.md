# Stage 1103: ContractsToProduction (contracts to funding, ownership, investment and production)

File: [`formal/ContractsToProduction.lean`](../../formal/ContractsToProduction.lean) (5 audited declarations; imports `EventEconomy`, `CapacityReplacement`). Not compiled in this backfill round; no CI verdict in evidence.

Status: **PARTIAL**. The function, bundle and margin are given. They are not equilibrium choices.

**Results.**

* `claims_keep_total`: paid obligations turned into claims, and traded, keep their total.
* `supplied_funding_network_bundle`: when the paid amount `F` buys an investment bundle `b`, units issued at value are worth `F`, capacity converges to `F / δ`, the network has exactly one gross output for demand `c0 + F b` with non-negative ownership prices, and the value of that demand is owners' residual plus wages. No interest is paid.
* `scaled_productivity_needed_NEGATIVE` (NEGATIVE): productivity of `A` alone is not enough. If `(1 + π) A` is not productive, ownership prices can have no non-negative solution.
* `witness_supplied_funding_network_bundle`: witness applying `supplied_funding_network_bundle` by name at `F = 1`, `v = 1`, `δ = 1`, `K0 = 0`, one good with input coefficient `1 / 2`, `π = 0`, wage `1`, labour `1`, base demand `0`, investment bundle `1`, with both productivity conditions checked; `supplied_funding_network_bundle_NEGATIVE` drops the single named hypothesis `hPπ` (productivity of `(1 + π) A`) in the same one-good model with only `π` raised to `1`, where `A` is still productive but `(1 + π) A = 1` is not and the price equation has no solution.

**Built on.** Stage 1067 (`claims_total`, `total_assign`, `units_value`), Stage 1073 (`converges`), Stage 1079 (`network_equilibrium`, `income_identity`), Stage 1100 (`payable`).


## Not claimed

That `F`, the bundle `b` or the margin `π` are chosen in equilibrium. They are given.

## Batch F hollow audit

PARTIAL bundle. Paid amount, investment bundle, margin and productive matrix are supplied. Units, capacity convergence and network legs are cited or derived from those supplied objects. Equilibrium choice of funding is OPEN. Exact severed link: funding amount is a free natural, not payable from contracts in the statement.
