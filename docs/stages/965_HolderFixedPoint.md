# Stage 965: HolderFixedPoint (total labour when the holder's hours feed back into its income)

Status: PROVED

File: [`formal/HolderFixedPoint.lean`](../../formal/HolderFixedPoint.lean) (6 audited declarations; imports Mathlib, `LabourIncomeEffect`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Wage-only households supply the total `L_w > 0` (Stage 957). The capital holder chooses hours as
in Stage 953, at the wage `w > 0`. Its capital income grows with total labour: `m = ρ L` with
`ρ ≥ 0`. (With constant returns, capital in use is proportional to labour; Stage 966.) Total labour
must then solve `L = L_w + ℓ*(w, ρ L, φ)`.

* `fixed`: `L* = w((1 + φ) L_w + 1) / ((1 + φ) w + φ ρ)` solves it.
* `unique`: no other `L` solves it.
* `interior_iff`: the holder's hours at `L*` are non-negative exactly when `φ ρ L_w ≤ w`.
* `idle_if`: if `w ≤ φ ρ L_w` and `ρ > 0`, then at `L = L_w` the holder's best choice is not to
  work. Total labour is then `L_w`.

So once the wage and the capital income per unit of labour are known, total labour and the holder's
hours are pinned down, in both the interior and the corner case.

## Not claimed

That the wage and `ρ` are themselves set by the same equilibrium. Stage 966 does this at the stationary state only.
