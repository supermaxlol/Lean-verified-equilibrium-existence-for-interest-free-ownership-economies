# Stage 973: ManySaverBounds (many savers: a ceiling on any share and bounds on the saving mass)

Status: PROVED

File: [`formal/ManySaverBounds.lean`](../../formal/ManySaverBounds.lean) (4 audited declarations; imports Mathlib, `ManySaverReduce`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Setting of Stage 967, with a stationary split `s` on the simplex and saving mass
`M = ∑ κ_j s_j`.

* `ceiling`: every share is at most `(1 + λγ + (1-λ)γ/n) / (1 + γ)`. This does not depend on the
  saving fractions: however frugal one household is, the equal part of issuance caps its share
  strictly below `1` when `n ≥ 2` and `λ < 1`.
* `ceiling_lt_one`: that cap is below `1` when `n ≥ 2`.
* `mass_le`, `le_mass`: the saving mass lies between the smallest and largest saving fraction.

## Not claimed

That the ceiling is reached.
