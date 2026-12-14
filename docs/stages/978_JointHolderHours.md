# Stage 978: JointHolderHours (the holder's hours in the joint stationary state)

Status: PROVED

File: [`formal/JointHolderHours.lean`](../../formal/JointHolderHours.lean) (3 audited declarations; imports Mathlib, `HolderIdleThreshold`, `HolderHoursResponse`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Combine Stage 974 (holder hours `L* - L_w = (w - φρL_w)/((1+φ)w + φρ)`) with Stage 976 (`ρ/w`
in deep parameters) at the joint stationary state.

* `hours_nonneg_iff`: the holder's stationary hours are non-negative exactly when
  `φ L_w α (1-β) ≤ (1-α)(1 - β(1-δ))`.
* `hours_pos_iff`: they are strictly positive exactly when the strict inequality holds.
* `more_workers_less_holder`: more worker labour strictly lowers the holder's stationary hours.

So a patient holder with a large workforce, or a high value of leisure, chooses not to work.
Whether it does is decided by `α, β, δ, φ, L_w` alone.

## Not claimed

The corner case is not re-solved here: when the condition fails, the formula gives negative hours, and the true choice is zero hours (Stage 965, `idle_if`).
