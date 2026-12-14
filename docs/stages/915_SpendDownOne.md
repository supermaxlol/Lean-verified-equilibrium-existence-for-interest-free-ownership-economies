# Stage 915: SpendDownOne (spending down wealth above the grant)

Status: PARTIAL

File: [`formal/SpendDownOne.lean`](../../formal/SpendDownOne.lean) (5 audited declarations; imports Mathlib, `ConstrainedEuler`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

The plan saves `s` at date 0 and nothing after: consumption `W0 - s`, then `R s + y`, then `y`.

* `plan_cons_zero`, `plan_cons_one`, `plan_cons_late`: its consumption path.
* `spend_down_optimal`: with the date-0 Euler equation, `β R (R s + y) ≤ y` and `β R ≤ 1`, the plan
  beats every no-borrowing plan at every horizon.
* `explicit_saving`: `s = (β R W0 - y) / (R (1 + β))` solves the date-0 Euler equation.

## Not claimed

Plans that save for two or more dates (larger starting wealth).
