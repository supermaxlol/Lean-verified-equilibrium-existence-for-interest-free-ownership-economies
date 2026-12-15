# Stage 910: ConstrainedJointState (the joined no-borrowing state)

Status: PARTIAL

File: [`formal/ConstrainedJointState.lean`](../../formal/ConstrainedJointState.lean) (1 audited declarations; imports Mathlib, `StationaryHolder`, `ConstrainedShares`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

* `constrained_joint_state`: in one statement, Stage 908's optimal plans (the most patient
  household holds all capital, the others consume their grant) and the share path these choices
  produce (Stage 909): constant from date 1, with the saver's share above and every other share
  exactly at the floor.

This is the joint path with the borrowing limit imposed and saving derived from the households'
problems.

## Not claimed

Convergence from other starting wealth; ties at top patience; `R` and grants given.
