# Stage 913: GrowingGrantHandToMouth (consuming growing grants)

Status: PROVED

File: [`formal/GrowingGrantHandToMouth.lean`](../../formal/GrowingGrantHandToMouth.lean) (5 audited declarations; imports Mathlib, `ConstrainedEuler`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Grants `g_t = y (1 + γ)^t`.

* `growing_grant_hand_to_mouth`: under no borrowing, if `β R ≤ 1 + γ`, consuming each grant is
  optimal at every horizon.
* `growing_grant_value`: its value is `Σ β^t (log y + t log (1 + γ))`.
* `growth_widens_hand_to_mouth`: faster grant growth keeps every hand-to-mouth household
  hand-to-mouth.

## Not claimed

That grants grow at exactly `γ` in the issuance economy; the case `β R > 1 + γ`.
