# Stage 1062: EvidenceAdmission (Evidence admission)

File: [`formal/EvidenceAdmission.lean`](../../formal/EvidenceAdmission.lean) (10 audited declarations; imports Mathlib, `EvidenceGate`, `EvidenceInterface`, `EscPrimitives`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

An event is admitted when at least `k` authorised reporters confirm it inside a window `[time, time + w]`.

**Results.**

* `admits_quorum`, `unauthorised_ignored`: only authorised reports count toward the quorum.
* `early_rejected`, `late_rejected`: reports outside the window are not admitted.
* `honest_quorum_true`: if honest reporters report the truth and fewer than `k` authorised reporters are dishonest, an admitted event happened.
* `false_recognised` (NEGATIVE): any on-time authorised quorum admits the event, true or not.
* `admits_univ`: with every reporter authorised and an open window, admission is Stage 532's acceptance rule.

**Built on.** Stage 532 (`reads_only_reports`), Stage 428 (`quorum_truth_428`, `certified_not_true_428`).

Status: **PROVED**.

## Not claimed

That reporters are honest. Recognition is not truth.
