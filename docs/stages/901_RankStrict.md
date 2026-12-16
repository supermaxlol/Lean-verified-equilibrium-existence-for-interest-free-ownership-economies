# Stage 901 — RankStrict (strict rank order on the joint path)

Status: PROVED

File: [`formal/RankStrict.lean`](../../formal/RankStrict.lean) (3 audited declarations; imports Mathlib, `RankPreservation`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 897 showed weak rank order is kept. Here the strict version: a household that starts
strictly richer and is at least as patient stays strictly richer at every date. The grant pulls
shares together but never makes them cross or touch.

* `issue_strictMono`: issuance keeps strict order.
* `patience_strict`: saving keeps strict order when the richer household is at least as patient.
* `jointPath_strict`: strict order holds at every date.

## Not claimed

Anything when the richer household is less patient.
