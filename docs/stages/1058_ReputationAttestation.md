# Stage 1058: ReputationAttestation (reputation and repeated attestation)

File: [`formal/ReputationAttestation.lean`](../../formal/ReputationAttestation.lean) (5 audited declarations; imports Mathlib, `StakeSlash`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

An honest attester earns `g` each period; a false report pays `b` once and ends its role; discount `δ`.

**Results.**

* `honest_value`: honesty from tomorrow on is worth `δ g / (1 - δ)`.
* `reputation_deters`: a false report does not pay exactly when `b ≤ δ g / (1 - δ)`.
* `patience_helps`: more patience deters more.
* `myopic_fails` (NEGATIVE): with `δ = 0` any positive bribe pays.

**Built on.** Stage 541 (`one_shot_541`).

Status: **PROVED**.

Boundary: these results follow from the evidence system's assumptions; they do not show that witnesses are truthful.

## Not claimed

Imperfect detection, or return under another name.
