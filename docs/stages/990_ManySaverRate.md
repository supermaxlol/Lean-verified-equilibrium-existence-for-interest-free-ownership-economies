# Stage 990: ManySaverRate (many savers: what sets the speed of convergence)

Status: PROVED

File: [`formal/ManySaverRate.lean`](../../formal/ManySaverRate.lean) (8 audited declarations; imports Mathlib, `ManySaverConverge`, `ManySaverBounds`). Not compiled in this backfill round; no CI verdict in evidence.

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

## Backfill audit

Witness: `equal_exact_witness` applies `equal_exact` by name at two
households each saving `1 / 2`, `γ = 1`, `λ = 0`, starting split
`![1, 0]`, one date, household `0`. NEGATIVE: `equal_exact_NEGATIVE`
drops the named hypothesis `hs0` (`Simplex s0`) in the same model,
starting from `![2, 0]`; the saving step renormalises it, household
`0` holds `3 / 4` after one date, and the exact formula fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
