# Stage 888 — TwoHouseholdJoint (two households: one resting point, reached from every start)

Status: PROVED

File: [`formal/TwoHouseholdJoint.lean`](../../formal/TwoHouseholdJoint.lean) (15 audited declarations; imports Mathlib, `GrantSaving`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 885 proved that the joint saving-and-issuance map has a resting share distribution, by
Brouwer. It did not prove that the point is unique or that the path reaches it. Here we prove
both for two households.

Let `x` be household 1's share. One date of the joint path sends `x` to

`F x = ((1 + λγ) g x + (1 - λ) γ / 2) / (1 + γ)`, with `g x = β₁ x / (β₁ x + β₂ (1 - x))`.

* `jointStep_two`: this is Stage 885's `jointStep` for `I = Fin 2`.
* `F_mem`, `F_mono`: `F` maps `[0,1]` into itself and is increasing.
* `fixed_unique`: if `γ > 0` and `λ < 1`, `F` has at most one fixed point in `[0,1]`. The proof
  turns `F x = x` into a quadratic `q` with `q 0 < 0 < q 1`. Two roots in `[0,1]` would force
  `q 0 · q 1 ≥ 0`.
* `path_converges`: from every start in `[0,1]` the path is monotone, so it converges, and its
  limit is a fixed point.
* `path_converges_unique`: every path converges to the same point.

## Not claimed

Three or more households; the speed of convergence.
