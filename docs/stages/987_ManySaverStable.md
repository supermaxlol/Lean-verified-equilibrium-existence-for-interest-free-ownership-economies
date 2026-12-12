# Stage 987: ManySaverStable (many savers: the stationary split is stable, with a geometric bound near it)

File: [`formal/ManySaverStable.lean`](../../formal/ManySaverStable.lean) (4 audited declarations; imports Mathlib, `ManySaverRatio`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx). Label: **PROVED** for the claims above.

Setting of Stage 986: `κ_i > 0`, `γ > 0`, `0 ≤ λ < 1`, the stationary split `s*` with mass `M*`,
and the factor `ρ < 1`.

* `ratio_path`: if the starting split satisfies `lo s*_i ≤ x_i ≤ hi s*_i` with `lo > 0`, then at
  every date `t` the path satisfies such bounds with `hi_t/lo_t - 1 ≤ ρ^t (hi/lo - 1)`.
* `err_le`: on the simplex, bounds `lo s*_i ≤ x_i ≤ hi s*_i` give
  `|x_i - s*_i| ≤ (hi/lo - 1) s*_i`.
* `interior_rate`: so from such a start, `|x_{t,i} - s*_i| ≤ ρ^t (hi/lo - 1) s*_i` at every date.
* `stable`: the stationary split is stable. For every `ε > 0` there is `δ > 0` such that a path
  starting within `δ` of `s*` in every share stays within `ε` of `s*` in every share at every date.

So the stationary split is locally stable, and the distance to it falls geometrically at the rate
`ρ`. Global convergence from every starting split, including splits with zero shares, is Stage 988.

## Not claimed

Convergence from starts on the boundary of the simplex (Stage 988).

## Builds on

Stage 986 (`ManySaverRatio`, imported) and Stage 985 (`ManySaverInvariant`).
