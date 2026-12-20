# Stage 1051: EvidenceCost (the cost and incentives of evidence)

File: [`formal/EvidenceCost.lean`](../../formal/EvidenceCost.lean) (12 audited declarations; imports Mathlib, `RandomAudit`, `BoundedPenalty`, `ArbiterIncentives`, `CostlyVerification`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

A false claim gains `G`; a check finds it with probability `a` and imposes `F`; a check costs `c`.

**Results.**

* `deters_iff`: the false claim does not pay exactly when `G ≤ a F`.
* `least_audit`, `least_audit_cost`: the least deterring rate is `G / F`, and its cost falls as the penalty rises.
* `no_audit_no_deterrence` (NEGATIVE): with no checks any positive gain pays.

* `least_audit_cost_composition`: `least_audit_cost` composed with Stage 313's `bounded_penalty_313`, applied in the proof; witness at `G = D = 4`, `F = 2`, `F' = 4`, `c = 1`; NEGATIVE drops `F ≤ F'` and the cost bound fails. `random_audit_308`, `audit_saving_308`, `arbiter_audit_418` and `costly_verification_301` remain aliases not used in proofs.

**Built on.** Stages 301, 308, 313 and 418.

Status: **PROVED**.

Boundary: these results follow from the evidence system's assumptions; they do not show that witnesses are truthful.

## Not claimed

Unbounded penalties.
