# Stage 1055: CorrelatedAttesters (multiple attesters and correlated errors)

File: [`formal/CorrelatedAttesters.lean`](../../formal/CorrelatedAttesters.lean) (9 audited declarations; imports Mathlib, `QuorumConsistency`, `EvidenceGate`, `OwnershipAMMAndConsensus`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

Attesters on a finite probability space.

**Results.**

* `independent_all_wrong`, `all_wrong_vanishes`: with independent errors, all `n` attesters are wrong with probability `e^n`, which goes to zero.
* `common_error_floor` (NEGATIVE): a common shock that makes all wrong puts a floor under the quorum's error, whatever the number of attesters.

* `common_error_quorum_composition`: `common_error_floor` composed with Stage 539's `quorum_consistent_539`, applied in the proof; witness with three attesters, `k = 2`, `f = 0`; NEGATIVE drops `hk` (four attesters, `k = 2`) and accept/reject together. Label unchanged: still PARTIAL for the attester/quorum claim.

**Aliases.** Stage 539 (`quorum_consistent_539`) is now applied in `common_error_quorum_composition`; Stage 428 (`quorum_truth_428`) and Stage 866 (`aumann_866`) remain aliases not used in proofs.

Status: **PARTIAL** for the attester/quorum claim, retained as this note's
conservative label; the formal header itself states no PROVED/PARTIAL label (a
model of how errors are correlated not claimed; only the two extremes are
treated), so the PARTIAL label has no counterpart in the header — mismatch
flagged, and no label is upgraded. No attester or quorum model is proved in this
module. Witness and NEGATIVE were already in-file
(`common_error_quorum_composition_witness`,
`common_error_quorum_composition_NEGATIVE`), so this round changed only this
note (label alignment; count verified 9).

Boundary: these results follow from the evidence system's assumptions; they do not show that witnesses are truthful.

## Not claimed

A model of partial correlation.
