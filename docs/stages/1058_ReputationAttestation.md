# Stage 1058: ReputationAttestation (reputation and repeated attestation)

File: [`formal/ReputationAttestation.lean`](../../formal/ReputationAttestation.lean) (8 audited declarations; imports Mathlib, `StakeSlash`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

An honest attester earns `g` each period; a false report pays `b` once and ends its role; discount `δ`.

**Results.**

* `honest_value`: honesty from tomorrow on is worth `δ g / (1 - δ)`.
* `reputation_deters`: a false report does not pay exactly when `b ≤ δ g / (1 - δ)`.
* `patience_helps`: more patience deters more.
* `myopic_fails` (NEGATIVE): with `δ = 0` any positive bribe pays.

* `reputation_one_shot_composition`: `reputation_deters` composed with Stage 541's `one_shot_541`, applied in the proof; witness at `b = 1`, `δ = 1/2`, `g = 2`, three attesters; NEGATIVE drops `hb` (`b = 3`) and deterrence fails.

**Built on.** Stage 541 (`one_shot_541`).

Status: the formal header states no PROVED/PARTIAL label (imperfect detection and
return under another name not claimed; `myopic_fails` is the header's NEGATIVE).
Label mismatch flagged: this note previously said **PROVED**, which has no counterpart
in the formal header; no label is upgraded or asserted beyond the header. Witness and
NEGATIVE were already in-file (`reputation_one_shot_composition_witness`,
`reputation_one_shot_composition_NEGATIVE`), so this round changed only this note
(label alignment; count verified 8).

Boundary: these results follow from the evidence system's assumptions; they do not show that witnesses are truthful.

## Not claimed

Imperfect detection, or return under another name.
