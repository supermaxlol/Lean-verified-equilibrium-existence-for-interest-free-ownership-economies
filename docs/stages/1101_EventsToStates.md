# Stage 1101: EventsToStates (events and evidence to valid recognised states)

File: [`formal/EventsToStates.lean`](../../formal/EventsToStates.lean) (3 audited declarations; imports `EventEconomy`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PROVED**. Conditional on the honesty bound.

**Results.**

* `state_valid`: every reachable state has paid inside final inside recognised, no reversed event recognised, and every recognised id names a recorded event admitted by an on-time authorised quorum.
* `recognised_happened`: if honest reporters tell the truth and fewer than `k` are dishonest, every recognised and every paid event happened.
* `recognised_not_happened_NEGATIVE` (NEGATIVE): without the honesty bound, a reachable state can recognise an event that did not happen. Honest reporters still report the truth.

**Built on.** Stage 1062 (`honest_quorum_true`), Stage 1068 (`reach_inv`), Stage 1069 (`admRule`, `recognition_not_truth`).


## Not claimed

That reporters are honest. Stages 1051-1058 give incentive conditions for it.
