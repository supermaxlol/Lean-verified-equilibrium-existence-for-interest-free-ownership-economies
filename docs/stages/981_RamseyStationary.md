# Stage 981: RamseyStationary (staying at the patient stationary stock is optimal, with partial depreciation)

Status: PROVED

File: [`formal/RamseyStationary.lean`](../../formal/RamseyStationary.lean) (5 audited declarations; imports Mathlib, `RamseySufficient`, `WageGrant`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Setting of Stage 980. Let `k* = K*_δ` (Stage 937) and `c* = A k*^α - δ k*`.

* `cstar_pos`: `c* > 0`.
* `stay_euler`: the constant path `k_t = k*` satisfies the Euler equation.
* `stay_tvc`: it satisfies transversality, `β^T k* / c* → 0`.
* `stay_value`: its discounted utility is `log c* / (1 - β)`.
* `stay_optimal`: starting from `K_0 = k*`, no feasible path with positive capital and
  consumption and a convergent utility sum does better than staying at `k*`.

So with any depreciation rate `0 ≤ δ ≤ 1`, the patient stationary state is not only a rest point
of the Euler equation but the optimum from that start.

## Not claimed

The optimal path from `K_0 ≠ k*` when `δ < 1` (no closed form is known to us, and existence is not proved here).
