# Stage 1055: CorrelatedAttesters (multiple attesters and correlated errors)

File: [`formal/CorrelatedAttesters.lean`](../../formal/CorrelatedAttesters.lean) (6 audited declarations; imports Mathlib, `QuorumConsistency`, `EvidenceGate`, `OwnershipAMMAndConsensus`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Attesters on a finite probability space.

**Results.**

* `independent_all_wrong`, `all_wrong_vanishes`: with independent errors, all `n` attesters are wrong with probability `e^n`, which goes to zero.
* `common_error_floor` (NEGATIVE): a common shock that makes all wrong puts a floor under the quorum's error, whatever the number of attesters.

**Aliases, not used in proofs.** Stage 539 (`quorum_consistent_539`), Stage 428 (`quorum_truth_428`), Stage 866 (`aumann_866`).

Status: **PARTIAL** for the attester/quorum claim. The arithmetic lemmas (`independent_all_wrong`, `all_wrong_vanishes`, `common_error_floor`) are PROVED; no attester or quorum model is proved in this module.

Boundary: these results follow from the evidence system's assumptions; they do not show that witnesses are truthful.

## Not claimed

A model of partial correlation.
