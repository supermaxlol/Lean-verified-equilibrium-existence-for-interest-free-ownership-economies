# Stage 1063: RecognitionTransitions (Recognition transitions)

File: [`formal/RecognitionTransitions.lean`](../../formal/RecognitionTransitions.lean) (10 audited declarations; imports Mathlib, `EvidenceGate`, `EscPrimitives`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Recognition is a transition system: each step adds one admitted, new event id.

**Results.**

* `reach_nodup`, `reach_admitted`: every reachable recognition list has no repeats and only admitted ids.
* `step_extends`, `reach_prefix`: recognition only grows.
* `recognised_finset`, `step_card`: each step adds exactly one id.

**Built on.** Stage 428 (`gated_certified`).

Status: **PROVED**.

## Not claimed

Liveness: that an admitted event is eventually recognised.

Alias composition (fix-brief round): `admitted_gated_composition` applies Stage 428's `gated_certified` (conditional leg, as in Stage 428) and `reach_admitted` in one proof, with `admitted_gated_composition_witness` (Stage 409 witness state/inputs, record `[0]`) and `admitted_gated_composition_NEGATIVE` (dropping `hnew`: re-recognising `0` does not grow the recognised set). No alias remains unused. Liveness remains OPEN.
