# Stage 1063: RecognitionTransitions (Recognition transitions)

File: [`formal/RecognitionTransitions.lean`](../../formal/RecognitionTransitions.lean) (7 audited declarations; imports Mathlib, `EvidenceGate`, `EscPrimitives`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Recognition is a transition system: each step adds one admitted, new event id.

**Results.**

* `reach_nodup`, `reach_admitted`: every reachable recognition list has no repeats and only admitted ids.
* `step_extends`, `reach_prefix`: recognition only grows.
* `recognised_finset`, `step_card`: each step adds exactly one id.

**Built on.** Stage 428 (`gated_certified`).

Status: **PROVED**.

## Not claimed

Liveness: that an admitted event is eventually recognised.
