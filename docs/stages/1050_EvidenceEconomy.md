# Stage 1050: EvidenceEconomy (the information and evidence economy)

File: [`formal/EvidenceEconomy.lean`](../../formal/EvidenceEconomy.lean) (6 audited declarations; imports Mathlib, `EvidenceInterface`, `EvidenceMechanism`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

A test reports on a true or false state with false-positive rate `α` and false-negative rate `β`; the prior of the true state is `p`.

**Results.**

* `accuracy_mono_alpha`, `accuracy_mono_beta`: lowering an error rate never lowers accuracy `p (1 - β) + (1 - p) (1 - α)`.
* `perfect_test`: with no errors the test is always right.
* `uninformative` (NEGATIVE): with `α + β = 1` a positive report is equally likely in either state.

**Built on.** Stage 532 (`reads_only_reports_532`), Stage 821 (`evidence_equilibrium_821`).

Status: **PROVED**.

Boundary: these results follow from the evidence system's assumptions; they do not show that witnesses are truthful.

## Not claimed

That reporters are truthful.
