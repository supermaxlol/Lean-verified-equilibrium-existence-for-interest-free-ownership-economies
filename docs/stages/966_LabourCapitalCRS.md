# Stage 966: LabourCapitalCRS (labour, wages and capital at the stationary state, solved together)

Status: PROVED

Scope check: The joint theorem uses the interior hours formula without requiring phi rho Lw at most w, so corner cases are not covered. The claims below are limited to what the Lean states.


File: [`formal/LabourCapitalCRS.lean`](../../formal/LabourCapitalCRS.lean) (4 audited declarations; imports Mathlib, `HolderFixedPoint`, `HolderLabour`, `WageGrant`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Output is `Y = A K^α L^(1-α)`. Write `k = K / L` for capital per unit of labour.

* `scale`: `A (k L)^α L^(1-α) = L · A k^α`. Output per unit of labour depends only on `k`.
* `exhaust`: output is paid out as `mpk(k) · K + wage(k) · L`. Capital income plus wages is all of
  output.
* `stationary`: at the stationary ratio `k* = K*_δ` of Stage 922, with `w = wage(k*)` and
  `ρ = (R - 1) k*`, the wage and `ρ` are positive and `β R = 1`.
* `joint`: total labour `L*` from Stage 965 is positive and solves the holder's feedback equation,
  and capital `K* = k* L*` is positive and pays out all of output.

So at the stationary state the capital ratio fixes the wage and the capital income per unit of
labour. These fix total labour and the holder's hours, which fix capital and output.

## Not claimed

The same loop off the stationary state, along a transition path.
