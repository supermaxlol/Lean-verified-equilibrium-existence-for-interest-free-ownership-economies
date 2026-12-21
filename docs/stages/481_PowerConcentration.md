# Stage 481: power costs flatter than quadratic concentrate ownership

Status: PROVED

File: [`formal/PowerConcentration.lean`](../../formal/PowerConcentration.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 11 clean audits, no sorryAx).

## Setup
Stage 468: with contribution cost `κc^p/p`, household `i` adds `(b x_i)^r` to its holdings each date (`b = θ/κ`, `r = 1/(p−1)`) under pure pro-rata payout. For `r ≥ 1` (`1 < p ≤ 2`) the larger-to-smaller holdings ratio never falls. Stage 474 proved equalisation for `r < 1`; the limit for `r > 1` was open.

## Results
- `ratio_step_eq`: exactly, with `ρ = w_L/w_f` and `a_f = (b x_f)^r`, `ρ' − ρ = (ρ^r − ρ)·a_f/(w_f + a_f)`.
- `gap_mono`: `ρ ↦ ρ^r − ρ` is nondecreasing on `[1, ∞)` for `r ≥ 1`.
- `harmonic_unbounded`: a sequence whose increments are at least `K/(A + (t+1)B)` with `K, A, B > 0` is unbounded.
- `ratio_tendsto_atTop`: for `b > 0` and `r > 1` (`1 < p < 2`), if `L` initially holds the most and `u_f < u_L`, then `w_L(t)/w_f(t) → ∞`.
- `share_tendsto_zero`: every household strictly below the initial leader has share → 0.
- `leader_share_tendsto_one`: with a unique initial leader, its share → 1.
- `tie_stays`: equal holdings stay equal.

## Reading
Under pure pro-rata payout the cost curvature decides the long run: `p > 2` equalises (474), `p = 2` freezes shares (462), and `1 < p < 2` concentrates ownership completely on the initial leaders. The proof is by contradiction: if the ratio stayed below `R`, the follower's share would stay above `1/(nR)`, its contribution above a constant, and the ratio's increments above a harmonic term, which diverges. A positive contributor share `lam` can reverse this when `lam(lam^(−r) − 1) < 1` (479).

## Open
- Rates of concentration.
- Power costs with `r > 1` under `lam > 0` when `lam(lam^(−r) − 1) ≥ 1`.

## Witness/NEGATIVE backfill
- `leader_share_tendsto_one_witness`: `b = 1`, `r = 2`, `u = ![1, 3]`, unique leader `1`; all hypotheses checked and `leader_share_tendsto_one` applied.
- `leader_share_tendsto_one_NEGATIVE`: same `b`/`r`/leader with named unique-leader hypothesis `hLs` dropped at tie `u = ![3, 3]`; composing `tie_stays`, share stays `1/2`, not `1`.
- Composition: imported `PowerCostFeedback.pstep`/`pos_iter`/`x`. Rates remain OPEN as above.
