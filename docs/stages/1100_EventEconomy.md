# Stage 1100: EventEconomy (a unified event-driven economy)

File: [`formal/EventEconomy.lean`](../../formal/EventEconomy.lean) (4 audited declarations; imports `EscTransition`, `IntegratedNetwork`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PROVED**. Reachable state and productive network assumptions are stated. Payments do not set demand or prices.

**Results.**

* `payable`, `payable_mono`: what a book of contracts owes at a set of recognised events, and that it grows with the set.
* `institutional_consistent`: at any reachable dispute state, paid is at most final, which is at most recognised; every recognised event was admitted; no reversed event is recognised.
* `unified_economy`: the institutional layer is consistent, and the productive layer has exactly one gross output per demand and non-negative ownership prices.

**Built on.** Stages 1063, 1064, 1068 (`reach_inv`), 1069 (`total_mono`), 1079 (`network_equilibrium`).


## Not claimed

That payments set the demand or prices of the productive layer. Stages 1103 and 1105 make that link under stated assumptions.
