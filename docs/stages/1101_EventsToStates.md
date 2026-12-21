# Stage 1101: EventsToStates (events and evidence to valid recognised states)

File: [`formal/EventsToStates.lean`](../../formal/EventsToStates.lean) (5 audited declarations; imports `EventEconomy`). Not compiled in this backfill round; no CI verdict in evidence.

Status: **PROVED**. Conditional on the honesty bound.

**Results.**

* `state_valid`: every reachable state has paid inside final inside recognised, no reversed event recognised, and every recognised id names a recorded event admitted by an on-time authorised quorum.
* `recognised_happened`: if honest reporters tell the truth and fewer than `k` are dishonest, every recognised and every paid event happened.
* `recognised_not_happened_NEGATIVE` (NEGATIVE): without the honesty bound, a reachable state can recognise an event that did not happen. Honest reporters still report the truth.
* `witness_recognised_happened`: witness applying `recognised_happened` by name with one authorised honest reporter reporting yes on time about event `0`, which happened, honesty bound `0 < 1`, and the reachable state recognising event `0`; `recognised_happened_NEGATIVE` drops the single named hypothesis `htruth` (honest reporters tell the truth) in the same model, where the honesty bound still holds but the honest reporter reports yes about an event that did not happen.

**Built on.** Stage 1062 (`honest_quorum_true`), Stage 1068 (`reach_inv`), Stage 1069 (`admRule`, `recognition_not_truth`).


## Not claimed

That reporters are honest. Stages 1051-1058 give incentive conditions for it.
