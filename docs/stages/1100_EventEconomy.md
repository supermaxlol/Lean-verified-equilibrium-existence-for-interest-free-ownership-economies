# Stage 1100: EventEconomy (a unified event-driven economy)

File: [`formal/EventEconomy.lean`](../../formal/EventEconomy.lean) (7 audited declarations; imports `EscTransition`, `IntegratedNetwork`). Not compiled in this backfill round; no CI verdict in evidence.

Status: **PARTIAL**. Reachable state and productive network assumptions are stated. Payments do not set demand or prices.

**Results.**

* `payable`, `payable_mono`: what a book of contracts owes at a set of recognised events, and that it grows with the set.
* `institutional_consistent`: at any reachable dispute state, paid is at most final, which is at most recognised; every recognised event was admitted; no reversed event is recognised.
* `institutional_and_network_bundle`: the institutional layer is consistent, and the productive layer has exactly one gross output per demand and non-negative ownership prices.
* `paid_without_reach_NEGATIVE` (NEGATIVE): without reachability, a paid event need not be final. The paid total can exceed the final total.
* `witness_institutional_and_network_bundle`: witness applying `institutional_and_network_bundle` by name at the state that recognises, finalises and pays event `0`, one contract paying one unit on it (paid total `1`), one good with input coefficient `1 / 2`, `π = 0`, wage `1`, labour `1`, demand `1`, with reachability and both productivity conditions checked; `institutional_and_network_bundle_NEGATIVE` drops the single named hypothesis `hs` (reachability) in the same model, where a state paying event `0` without finalising it has paid total `1` exceeding final total `0` and is not reachable.

**Built on.** Stages 1063, 1064, 1068 (`reach_inv`), 1069 (`total_mono`), 1079 (`network_equilibrium`).


## Not claimed

That payments set the demand or prices of the productive layer. Stages 1103 and 1105 make that link under stated assumptions.

## Batch F hollow audit

PARTIAL bundle. Institutional consistency and network equilibrium are proved separately and conjoined. Payments do not set demand or prices. That link is OPEN here.
