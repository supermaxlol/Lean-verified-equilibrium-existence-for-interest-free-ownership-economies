# Stage 1061: EventHistory (Event histories)

File: [`formal/EventHistory.lean`](../../formal/EventHistory.lean) (10 audited declarations; imports Mathlib, `EvidenceGate`, `AtomicEscrow`, `EscPrimitives`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

A well-formed history has distinct event ids and nondecreasing times.

**Results.**

* `wf_nil`, `wf_append`, `wf_prefix`: well-formedness is kept by the empty history, by appending a later event with a new id, and by prefixes.
* `id_determines`, `find_id`: an id names at most one event, and lookup by id returns it.
* `wf_time_mono`, `provenance_nonempty`: times are ordered along the history; when every recorded event must name a reporter, each one does.

**Built on.** Stage 428 (`gated_log_prefix`, `gated_replay`), the escrow store (`stored_event_identity`).

Status: **PROVED**.

## Not claimed

That the recorded events are the events that happened.
