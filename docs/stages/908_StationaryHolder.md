# Stage 908: StationaryHolder (who holds capital in the no-borrowing stationary state)

Status: PARTIAL

File: [`formal/StationaryHolder.lean`](../../formal/StationaryHolder.lean) (4 audited declarations; imports Mathlib, `ConstrainedEuler`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

* `holder_cons`: holding capital `K` forever gives consumption `(R - 1) K + y`.
* `patient_holder_optimal`: when `β R = 1`, holding `K` forever is optimal over the infinite horizon.
* `stationary_forces_rate`: a household that holds positive capital at a stationary point must
  have `β R = 1`.
* `stationary_ownership`: with one most patient household (`β_{i0} R = 1`) and all others
  `β_i R ≤ 1`, capital clears with the most patient household holding all of it, and every other
  household's best plan is to consume its grant.

## Not claimed

Ties at top patience; convergence from other starting wealth; `R` and the grants are given here (Stage 917 sets `R` from production).
