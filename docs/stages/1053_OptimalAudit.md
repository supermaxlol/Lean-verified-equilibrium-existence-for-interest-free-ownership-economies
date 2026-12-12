# Stage 1053: OptimalAudit (optimal audit under a budget)

File: [`formal/OptimalAudit.lean`](../../formal/OptimalAudit.lean) (3 audited declarations; imports Mathlib, `EvidenceCost`, `ArbiterIncentives`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Claims with gains `G i`, penalty `F`, check cost `c`, budget `B`.

**Results.**

* `deter_all_iff`: deterring every claim at least cost fits the budget exactly when `c ∑ G i / F ≤ B`.
* `budget_short` (NEGATIVE): with a smaller budget, every plan within it leaves some claim checked below its deterring rate.

**Built on.** Stage 1051, Stage 418 (`least_audit_418`).

Status: **PROVED**.

Boundary: these results follow from the evidence system's assumptions; they do not show that witnesses are truthful.

## Not claimed

Which claims to leave undeterred.
