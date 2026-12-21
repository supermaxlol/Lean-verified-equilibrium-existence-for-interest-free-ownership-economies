# Stage 1063: RecognitionTransitions (Recognition transitions)

File: [`formal/RecognitionTransitions.lean`](../../formal/RecognitionTransitions.lean) (10 audited declarations; imports Mathlib, `EvidenceGate`, `EscPrimitives`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

Recognition is a transition system: each step adds one admitted, new event id.

**Results.**

* `reach_nodup`, `reach_admitted`: every reachable recognition list has no repeats and only admitted ids.
* `step_extends`, `reach_prefix`: recognition only grows.
* `recognised_finset`, `step_card`: each step adds exactly one id.

**Built on.** Stage 428 (`gated_certified`).

Status: the formal header states no PROVED/PARTIAL label (that `adm` is the
right rule and reversal of a recognition not claimed; the composition is
labelled PARTIAL integration in-file and liveness remains OPEN). Label mismatch
flagged: this note previously said **PROVED**, which has no counterpart in the
formal header; no label is upgraded or asserted beyond the header. Witness and
NEGATIVE were already in-file (`admitted_gated_composition_witness`, applying
`admitted_gated_composition` by name, and
`admitted_gated_composition_NEGATIVE`, dropping the named hypothesis `hnew`),
so this round changed only this note (label alignment; count verified 10).

## Not claimed

Liveness: that an admitted event is eventually recognised.

Alias composition (fix-brief round): `admitted_gated_composition` applies Stage 428's `gated_certified` (conditional leg, as in Stage 428) and `reach_admitted` in one proof, with `admitted_gated_composition_witness` (Stage 409 witness state/inputs, record `[0]`) and `admitted_gated_composition_NEGATIVE` (dropping `hnew`: re-recognising `0` does not grow the recognised set). No alias remains unused. Liveness remains OPEN.
