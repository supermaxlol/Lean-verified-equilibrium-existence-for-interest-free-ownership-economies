# Stage 1057: EvidenceSafety (safety of evidence-dependent transitions)

File: [`formal/EvidenceSafety.lean`](../../formal/EvidenceSafety.lean) (8 audited declarations; imports Mathlib, `DisputeFinality`, `RecognitionTransitions`, `QuorumConsistency`, `EscTransition`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

Transition systems driven by evidence.

**Results.**

* `invariant_reach`: a property kept by every step holds at every reachable state.
* `safety_1068`: the dispute invariant (paid inside final inside recognised, nothing reversed is final) holds at every reachable state.

* `invariant_consistency_composition`: `invariant_reach` composed with Stage 539's `consistency_539`, applied in the proof (not merely cited); witness with three attesters at threshold `2`; NEGATIVE drops `Fintype.card A + f < 2 * k` (threshold `1`) and both sides reach the threshold. PARTIAL integration: `safety_1068`, `no_double_recognition_1063` and `esc_1069` remain aliases not used in proofs.

**Built on.** Stage 1063 (`no_double_recognition_1063`), Stage 539 (`consistency_539`), Stage 1069 (`esc_1069`).

Status: the formal header states no PROVED/PARTIAL label (liveness not claimed; the
composition is labelled PARTIAL integration in-file, with `safety_1068`,
`no_double_recognition_1063` and `esc_1069` remaining aliases not used in proofs).
Label mismatch flagged: this note previously said **PROVED**, which has no counterpart
in the formal header; no label is upgraded or asserted beyond the header. Witness and
NEGATIVE were already in-file (`invariant_consistency_composition_witness`,
`invariant_consistency_composition_NEGATIVE`), so this round changed only this note
(label alignment; count verified 8).

Boundary: these results follow from the evidence system's assumptions; they do not show that witnesses are truthful.

## Not claimed

Liveness.
