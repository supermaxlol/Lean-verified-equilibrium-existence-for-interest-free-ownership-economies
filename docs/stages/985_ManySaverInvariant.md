# Stage 985: ManySaverInvariant (many savers: the simplex is invariant and the map's fixed point is the split of Stages 967 to 969)

File: [`formal/ManySaverInvariant.lean`](../../formal/ManySaverInvariant.lean) (10 audited declarations; imports Mathlib, `ManySaverMap`, `ManySaverExist`, `ManySaverUnique`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx). Label: **PROVED** for the claims above.

Setting of Stage 984, with fixed saving fractions `κ_i > 0`, `γ ≥ 0` and `0 ≤ λ ≤ 1`. The share
path is `x_{t+1} = stepK γ λ κ x_t` (`path`).

* `step_simplex`: the map sends the simplex into itself.
* `step_floor`: every new share is at least the equal-issuance floor `c / (1 + γ)`.
* `path_simplex`, `path_floor`: the path stays on the simplex at every date, and from date 1 on
  every share is at least the floor, whatever the starting split (households may start at zero).
* `fixed_iff_eigen`: on the simplex, `s` is stationary exactly when `lin s = (1 + γ) M(s) s`, so
  a stationary split is a positive eigenvector of the matrix of Stage 984.
* `fixed_iff_share`: on the simplex, `s` is stationary exactly when `s_i = share_i(M)` with
  `M = ∑ κ_j s_j`, every `den_i(M) > 0` and `F(M) = 1`: the equations of Stage 967.
* `exists_unique_fixed`: if `γ > 0` and `λ < 1`, exactly one split on the simplex is stationary
  (Stages 968 and 969), and it is above the floor (`fixed_floor`).

## Not claimed

That the path reaches the stationary split. That is Stages 986 to 988.

## Builds on

Stages 984 (`ManySaverMap`), 968 (`ManySaverExist`) and 969 (`ManySaverUnique`), all imported, and Stage 967 (`ManySaverReduce`).
