# Stage 990: ManySaverRate (many savers: what sets the speed of convergence)

File: [`formal/ManySaverRate.lean`](../../formal/ManySaverRate.lean) (6 audited declarations; imports Mathlib, `ManySaverConverge`, `ManySaverBounds`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx). Label: **PROVED** for the claims above.

Setting of Stages 986 to 988. Write `θ = (1 + λγ) / (1 + γ)`, the weight that issuance leaves on old
holdings, and `ρ = θ κ_max / M*` for the factor of Stage 986, so Stage 988 gives
`|x_{t+1,i} - s*_i| ≤ ρ^t (1/f² - 1) s*_i`.

* `theta_le_rate`: `θ ≤ ρ`. Convergence is never proved faster than the issuance weight allows.
* `rate_le_ratio`: `ρ ≤ θ κ_max / κ_min`. With `ρ < 1` (Stage 986), the factor lies in
  `[θ, min(1, θ κ_max/κ_min))`, so it is set by the issuance mix and growth (`θ`) and by how unequal
  saving is (`κ_max/κ_min`).
* `equal_rate`: if every household saves the same fraction, `ρ = θ`.
* `equal_exact`: and then the path is exactly geometric: `x_{t,i} - 1/n = θ^t (x_{0,i} - 1/n)`.
  So the factor `ρ = θ` is attained and the rate of Stage 988 cannot be improved in that case.

## Not claimed

The exact asymptotic rate (the second eigenvalue of the matrix of Stage 984) when saving is
unequal.

## Builds on

Stages 988 (`ManySaverConverge`) and 973 (`ManySaverBounds`), both imported, and Stages 984
and 986.
