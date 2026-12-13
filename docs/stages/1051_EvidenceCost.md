# Stage 1051: EvidenceCost (the cost and incentives of evidence)

File: [`formal/EvidenceCost.lean`](../../formal/EvidenceCost.lean) (9 audited declarations; imports Mathlib, `RandomAudit`, `BoundedPenalty`, `ArbiterIncentives`, `CostlyVerification`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

A false claim gains `G`; a check finds it with probability `a` and imposes `F`; a check costs `c`.

**Results.**

* `deters_iff`: the false claim does not pay exactly when `G ≤ a F`.
* `least_audit`, `least_audit_cost`: the least deterring rate is `G / F`, and its cost falls as the penalty rises.
* `no_audit_no_deterrence` (NEGATIVE): with no checks any positive gain pays.

**Built on.** Stages 301, 308, 313 and 418.

Status: **PROVED**.

Boundary: these results follow from the evidence system's assumptions; they do not show that witnesses are truthful.

## Not claimed

Unbounded penalties.
