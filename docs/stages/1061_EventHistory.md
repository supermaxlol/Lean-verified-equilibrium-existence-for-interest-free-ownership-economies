# Stage 1061: EventHistory (Event histories)

File: [`formal/EventHistory.lean`](../../formal/EventHistory.lean) (13 audited declarations; imports Mathlib, `EvidenceGate`, `AtomicEscrow`, `EscPrimitives`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

A well-formed history has distinct event ids and nondecreasing times.

**Results.**

* `wf_nil`, `wf_append`, `wf_prefix`: well-formedness is kept by the empty history, by appending a later event with a new id, and by prefixes.
* `id_determines`, `find_id`: an id names at most one event, and lookup by id returns it.
* `wf_time_mono`, `provenance_nonempty`: times are ordered along the history; when every recorded event must name a reporter, each one does.

* `wf_stored_composition`: `wf_nil` composed with the escrow store's `stored_event_identity`, applied in the proof (not merely cited); witness at `K = Unit`, `n = 1`; NEGATIVE records identifier `1` twice and the history is not well-formed. PARTIAL integration: `gated_log_prefix` and `gated_replay` remain aliases not used in proofs.

**Built on.** Stage 428 (`gated_log_prefix`, `gated_replay`), the escrow store (`stored_event_identity`).

Status: the formal header states no PROVED/PARTIAL label (truth of dates or
provenance and clock agreement not claimed; the composition is labelled PARTIAL
integration in-file, with `gated_log_prefix` and `gated_replay` remaining aliases not
used in proofs). Label mismatch flagged: this note previously said **PROVED**, which
has no counterpart in the formal header; no label is upgraded or asserted beyond the
header. Witness and NEGATIVE were already in-file (`wf_stored_composition_witness`,
`wf_stored_composition_NEGATIVE`), so this round changed only this note (label
alignment; count verified 13).

## Not claimed

That the recorded events are the events that happened.
