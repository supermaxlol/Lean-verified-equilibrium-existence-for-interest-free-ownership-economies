# Stage 1062: EvidenceAdmission (Evidence admission)

File: [`formal/EvidenceAdmission.lean`](../../formal/EvidenceAdmission.lean) (15 audited declarations; imports Mathlib, `EvidenceGate`, `EvidenceInterface`, `EscPrimitives`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

An event is admitted when at least `k` authorised reporters confirm it inside a window `[time, time + w]`.

**Results.**

* `admits_quorum`, `unauthorised_ignored`: only authorised reports count toward the quorum.
* `early_rejected`, `late_rejected`: reports outside the window are not admitted.
* `honest_quorum_true`: if honest reporters report the truth and fewer than `k` authorised reporters are dishonest, an admitted event happened.
* `false_recognised` (NEGATIVE): any on-time authorised quorum admits the event, true or not.
* `admits_univ`: with every reporter authorised and an open window, admission is Stage 532's acceptance rule.

* `admits_certified_composition`: `admits_quorum` composed with Stage 428's `certified_not_true_428`, applied in the proof (not merely cited); witness with one authorised attester at quorum `1`; NEGATIVE drops admission and a `false` report does not meet a quorum of `2`. PARTIAL integration: `quorum_truth_428` remains an alias not used in proofs.

**Built on.** Stage 532 (`reads_only_reports`), Stage 428 (`quorum_truth_428`, `certified_not_true_428`).

Status: the formal header states no PROVED/PARTIAL label (that the authorised
set is honest, that `f < k` holds for any real set of attesters, and
authentication of attesters not claimed; the composition is labelled PARTIAL
integration in-file, with `quorum_truth_428` remaining an alias not used in
proofs). Label mismatch flagged: this note previously said **PROVED**, which has
no counterpart in the formal header; no label is upgraded or asserted beyond the
header. Witness and NEGATIVE were already in-file
(`witness_honest_quorum_true`, applying `honest_quorum_true` by name, and
`honest_quorum_true_NEGATIVE`, dropping the named hypothesis `hfew`, plus
`admits_certified_composition_witness` and
`admits_certified_composition_NEGATIVE`), so this round changed only this note
(label alignment; count corrected 13 to 15).

## Not claimed

That reporters are honest. Recognition is not truth.
