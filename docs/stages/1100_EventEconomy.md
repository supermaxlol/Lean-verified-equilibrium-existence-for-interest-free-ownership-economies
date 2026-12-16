# Stage 1100: EventEconomy (a unified event-driven economy)

File: [`formal/EventEconomy.lean`](../../formal/EventEconomy.lean) (5 audited declarations; imports `EscTransition`, `IntegratedNetwork`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Reachable state and productive network assumptions are stated. Payments do not set demand or prices.

**Results.**

* `payable`, `payable_mono`: what a book of contracts owes at a set of recognised events, and that it grows with the set.
* `institutional_consistent`: at any reachable dispute state, paid is at most final, which is at most recognised; every recognised event was admitted; no reversed event is recognised.
* `institutional_and_network_bundle`: the institutional layer is consistent, and the productive layer has exactly one gross output per demand and non-negative ownership prices.
* `paid_without_reach_NEGATIVE` (NEGATIVE): without reachability, a paid event need not be final. The paid total can exceed the final total.

**Built on.** Stages 1063, 1064, 1068 (`reach_inv`), 1069 (`total_mono`), 1079 (`network_equilibrium`).


## Not claimed

That payments set the demand or prices of the productive layer. Stages 1103 and 1105 make that link under stated assumptions.

## Batch F hollow audit

PARTIAL bundle. Institutional consistency and network equilibrium are proved separately and conjoined. Payments do not set demand or prices. That link is OPEN here.
