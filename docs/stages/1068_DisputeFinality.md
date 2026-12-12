# Stage 1068: DisputeFinality (Disputes and finality)

File: [`formal/DisputeFinality.lean`](../../formal/DisputeFinality.lean) (12 audited declarations; imports Mathlib, `DisputeAudit`, `FormedDispute`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Recognised events can be reversed while open, then finalised; only final, unreversed events are paid.

**Results.**

* `inv_step`, `reach_inv`, `run_inv`: paid is inside final, final inside recognised, and reversed events are never final.
* `paid_final`, `step_final`, `run_final`: payment needs finality, and finality is never undone.
* `reversed_unpaid`, `reverse_needs_open`: a reversed event is never paid, and only an open event can be reversed.

**Built on.** Stage 413 (`audit_conservation`, `audit_paid_attested`, `audit_paid_upheld`), Stage 793 (`funded_dispute`).

Status: **PROVED**.

## Not claimed

That disputes are resolved correctly.
