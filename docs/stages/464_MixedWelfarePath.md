# Stage 464: the welfare path under mixed payout rules

Status: PROVED

File: [`formal/MixedWelfarePath.lean`](../../formal/MixedWelfarePath.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits, no sorryAx).

## Setup
This uses the dynamic of stage 463. Household `i` keeps `k_i = lam + (1−lam)x_i` of what its contribution produces and contributes `c_i = θk_i/κ`.

## Results
- `msurplus_formula`: total surplus is `Seq − (θ²(1−lam)²/(2κ))Σ(x_i − 1/n)²`, where `Seq` is the surplus at equal holdings.
- `gapsq_iterate`: `Σ(x_i(t) − 1/n)² = P_t²·Σ(x_i(0) − 1/n)²`, where `P_t` is stage 463's product.
- `msurplus_iterate`: the exact surplus at every date.
- `welfare_mono`: for `lam ∈ [0, 1]`, total surplus never falls from one date to the next.
- `welfare_limit`: for `lam ∈ (0, 1]`, total surplus converges to the equal-holdings level `Seq`.

With any `lam > 0`, output rises over time towards the equal-holdings level. With `lam = 0` (462) it stays at its initial level.

## Open
- Risk aversion.
- Non-quadratic costs.
- Welfare paths for individual households rather than the total.

Four tests: `welfare_limit_witness` applies `welfare_limit` and `welfare_mono` at `θ=κ=1`, `lam=1/2`, holdings `(3,1)`: total surplus rises to `Seq = 15/16`. `welfare_limit_NEGATIVE` keeps `θ, κ` and the holdings and drops the named hypothesis `hl0` (`0 < lam`) at `lam=0`: surplus stays at `11/16`, not `Seq = 3/4`. Composition: the gap product `P` and share dynamics are stage 463's. Hollow: `11/16`, `15/16` and `3/4` are computed surplus levels.
