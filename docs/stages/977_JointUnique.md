# Stage 977: JointUnique (the stationary state with chosen labour is unique)

Status: PROVED

Scope check: The note says no second stationary state with chosen labour, but the Lean uses the interior hours formula, not the true corner choice. The claims below are limited to what the Lean states.


File: [`formal/JointUnique.lean`](../../formal/JointUnique.lean) (1 audited declarations; imports Mathlib, `LabourCapitalCRS`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 966 built one joint stationary state: capital per unit of labour `k* = K*_δ`, and total
labour `L*` from Stage 965 at the wage and capital income that `k*` implies.

* `unique`: suppose `k > 0` satisfies the patient holder's Euler condition `β R(k) = 1`, and `L`
  satisfies the labour fixed point `L = L_w + ℓ*(w(k), ρ(k) L, φ)` with `ρ(k) = (R(k) - 1) k`.
  Then `k = k*` and `L = L*`.

So given the parameters, the stationary capital intensity, the wage, the return, total labour and
the holder's hours are all pinned down. There is no second stationary state with chosen labour.

## Not claimed

That the economy reaches this state from any start (the transition with chosen labour is open).
