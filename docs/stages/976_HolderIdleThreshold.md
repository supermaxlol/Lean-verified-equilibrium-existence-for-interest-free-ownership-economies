# Stage 976: HolderIdleThreshold (when the holder works, in terms of deep parameters only)

Status: PROVED

File: [`formal/HolderIdleThreshold.lean`](../../formal/HolderIdleThreshold.lean) (4 audited declarations; imports Mathlib, `LabourCapitalCRS`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

At the patient stationary stock `k* = K*_δ` (Stage 966), write `w = (1-α)A k*^α` for the wage
and `ρ = (R(k*) - 1) k*` for the holder's net capital income per unit of labour.

* `ratio`: `α w (1 - β) = (1 - α) ρ (1 - β(1-δ))`. The ratio `ρ / w` does not depend on `A`.
* `works_iff`: the holder's hours are non-negative (Stage 965) exactly when
  `φ L_w α (1-β) ≤ (1-α)(1 - β(1-δ))`.
* `works_strict_iff`: the strict version.
* `labour_share`: labour's share of net output is
  `w/(ρ + w) = (1-α)(1-β(1-δ)) / ((1-α)(1-β(1-δ)) + α(1-β))`.

So whether the capital holder works depends only on `α, β, δ`, its leisure weight `φ` and worker
labour `L_w`, not on productivity `A`.

## Not claimed

Any statement away from the stationary state.
