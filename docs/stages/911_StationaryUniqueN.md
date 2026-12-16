# Stage 911: StationaryUniqueN (one resting distribution for any patience)

Status: PROVED

File: [`formal/StationaryUniqueN.lean`](../../formal/StationaryUniqueN.lean) (8 audited declarations; imports Mathlib, `GrantSaving`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

For the unconstrained joint path of Stage 885 with `γ > 0` and `λ < 1`:

* `fixed_eq`, `fixed_pos`, `denom_pos`: a resting distribution satisfies
  `s_i ((1 + γ) B - (1 + λγ) β_i) = c B` with `B = Σ β_j s_j`, `c = (1 - λ)γ/n`; all shares and
  denominators are positive.
* `stationary_formula`: `s_i = c B / ((1 + γ) B - (1 + λγ) β_i)`.
* `fixed_secular`: `Σ_i c β_i / ((1 + γ) B - (1 + λγ) β_i) = 1`, strictly falling in `B`.
* `stationary_unique`: two resting distributions are equal, for any number of households and any
  patience.
* `stationary_patience_order`: more patient households hold larger resting shares.

## Not claimed

Convergence to the resting distribution with unequal patience and three or more households.
