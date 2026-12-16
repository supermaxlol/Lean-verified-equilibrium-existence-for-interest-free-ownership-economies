# Stage 918: ConstraintLowersShares (the borrowing limit lowers impatient shares to the floor)

Status: PROVED

File: [`formal/ConstraintLowersShares.lean`](../../formal/ConstraintLowersShares.lean) (2 audited declarations; imports Mathlib, `StationaryUniqueN`, `ConstrainedShares`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

* `unconstrained_above_floor`: every unconstrained resting share (Stage 911) is strictly above
  the floor `(1 - λ) γ / n / (1 + γ)`.
* `constraint_lowers_shares`: each non-saver's no-borrowing share (the floor, Stage 909) is
  strictly below its unconstrained resting share.

## Not claimed

The size of the gap in closed form; the many-saver constrained case.
