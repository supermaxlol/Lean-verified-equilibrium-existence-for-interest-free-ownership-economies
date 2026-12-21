# Stage 476: equalisation under mixed payout rules with general contribution responses

Status: PROVED

File: [`formal/MixedGeneralLimit.lean`](../../formal/MixedGeneralLimit.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 11 clean audits, no sorryAx).

## Setup
Under a mixed payout rule household `i` keeps `k_i = lam + (1 − lam)x_i` of what its contribution produces (463) and contributes `g(k_i)`. Stages 463–464 treated linear `g`; 467/473 and 468/474 treated risk aversion and power costs only for `lam = 0`. `Admissible g lam`: `0 < lam ≤ 1` and, on `[lam, 1]`, `g > 0`, `g` nondecreasing, `g(k)/k` nonincreasing.

## Results
- `k_ratio`: if `x_j = ρx_i` with `ρ ≥ 1` then `k_j ≤ k_i(1 + (1−lam)(ρ−1))`.
- `step_contract`: `ρ' − 1 ≤ (ρ − 1)(1 − lam·g(k_i)/(u_i + g(k_i)))`.
- `ratio_tendsto_one`, `share_tendsto`: for every admissible `g`, every ratio tends to 1 and every share to `1/n`.
- `power_admissible`: `g(k) = (bk)^r` with `b > 0`, `0 ≤ r ≤ 1` (`p ≥ 2`).
- `risk_admissible`: `g(k) = θk/(κ + vk²)` with `θ > 0`, `0 ≤ v ≤ κ`.
- `power_share_tendsto`, `risk_share_tendsto`: the two families equalise for any `lam > 0`.

## Reading
Any positive contributor share `lam` equalises ownership in the limit for a broad class of contribution responses, not only the linear one.

## Open
- Power costs with `r > 1` and risk aversion with `v > κ` when `lam > 0` (partly closed by 479).
- Rates of convergence for non-linear `g`.

## Witness/NEGATIVE backfill
- `share_tendsto_witness`: power response `g k = (1 * k) ^ (1/2)`, `lam = 1/2`, `u = ![1, 3]`; admissibility composed from `power_admissible`, then `share_tendsto` applied.
- `share_tendsto_NEGATIVE`: same `lam`/`u` with named `Admissible.pos` dropped at `g = 0` (other admissibility fields retained); holdings frozen, share stays `1/4`, not `1/2`.
- Composition: imported `HoldingsFeedback.x` and this stage's `gstep`; rates remain OPEN as above.
