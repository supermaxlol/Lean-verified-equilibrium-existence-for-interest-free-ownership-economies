# Stage 1104: DynamicSettlement (execution, settlement, disputes and governance over time)

File: [`formal/DynamicSettlement.lean`](../../formal/DynamicSettlement.lean) (7 audited declarations; imports `StatesToRights`, `GovernanceComparison`). Not compiled in this backfill round; no CI verdict in evidence.

Status: **PROVED**. Finite runs only. Dispute termination is not claimed.

**Results.**

* `reach_run`: a run from a reachable state ends in a reachable state.
* `settlement_path`: along any run the amount settled never falls, final events stay final, and no reversed event is paid.
* `distribution_total`: paying the settled total by the governance rule of Stage 1088 pays out exactly that total.
* `waterfall_total`: a priority waterfall pays the smaller of the pool and the claims.
* `reversed_paid_without_reach_NEGATIVE` (NEGATIVE): without reachability, a reversed event can be paid. The empty run does not repair the state.
* `witness_settlement_path`: witness applying `settlement_path` by name from the reachable state where event `0` is recognised and final, along one pay step, with one contract paying one unit on it, so the settled amount rises to `1`; `settlement_path_NEGATIVE` drops the single named hypothesis `hs` (reachability) in the same model, where a state with event `0` both reversed and paid is not reachable and the empty run does not repair it.

**Built on.** Stage 1068 (`reach_inv`, `run_final`, `reversed_unpaid`), Stage 1102 (`settled_mono`), Stage 1088 (`mix_total`), Stage 1067 (`waterfall_sum`).


## Not claimed

That disputes end. A run is any finite sequence of steps.
