# Stage 1057: EvidenceSafety (safety of evidence-dependent transitions)

File: [`formal/EvidenceSafety.lean`](../../formal/EvidenceSafety.lean) (5 audited declarations; imports Mathlib, `DisputeFinality`, `RecognitionTransitions`, `QuorumConsistency`, `EscTransition`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Transition systems driven by evidence.

**Results.**

* `invariant_reach`: a property kept by every step holds at every reachable state.
* `safety_1068`: the dispute invariant (paid inside final inside recognised, nothing reversed is final) holds at every reachable state.

**Built on.** Stage 1063 (`no_double_recognition_1063`), Stage 539 (`consistency_539`), Stage 1069 (`esc_1069`).

Status: **PROVED**.

Boundary: these results follow from the evidence system's assumptions; they do not show that witnesses are truthful.

## Not claimed

Liveness.
