# Stage 479: equalisation under mixed payout rules without monotone contributions

Status: PROVED

File: [`formal/BoundedMixedLimit.lean`](../../formal/BoundedMixedLimit.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 13 clean audits, no sorryAx).

## Setup
Stage 476 assumed the contribution response `g` is nondecreasing on `[lam, 1]` and that `g(k)/k` is nonincreasing. Two cases stayed open when `lam > 0`: risk aversion with `v > κ` (then `g(k) = θk/(κ + vk²)` falls on part of `[lam, 1]`) and power costs with `1 < p < 2` (then `g(k) = (bk)^r` with `r > 1`, so `g(k)/k` rises).

`Bounded g lam L gmin gmax`: `0 < lam ≤ 1`; `0 < gmin ≤ g ≤ gmax` on `[lam, 1]`; and the chord condition `g(b)·a ≤ g(a)·(a + L(b − a))` for `lam ≤ a ≤ b ≤ 1`, with `0 ≤ L` and `L(1 − lam) < 1`. Monotonicity is not assumed, so the order of holdings can flip.

## Results
- `step_contract`: if `w_i ≤ w_j` then `w'_j/w'_i − 1 ≤ (w_j/w_i − 1)(1 − (1 − L(1−lam))·g(k_i)/(w_i + g(k_i)))`.
- `flip_bound`: if `w_i ≤ w_j` then `w'_i/w'_j − 1 ≤ (gmax − gmin)/(w_i + gmin)`, so a flip can only leave the pair close to equal.
- `max_contract_tendsto`: if `a_{t+1} ≤ max(a_t(1 − c/(t+1)), D_t)` with `0 < c < 1`, `a ≥ 0` and `D_t → 0`, then `a_t → 0`.
- `ratio_tendsto_one`, `share_tendsto`: under `Bounded`, every holdings ratio tends to 1 and every share to `1/n`.
- `risk_bounded`, `risk_share_tendsto`: mean-variance contributors with any `v ≥ 0` (including `v > κ`) and any `lam > 0`.
- `power_bounded`, `power_share_tendsto`: power costs with `r ≥ 1` (`1 < p ≤ 2`) when `lam(lam^(−r) − 1) < 1`.

## Reading
A positive contributor share `lam` equalises ownership even when contributions are not monotone in the retained share, provided they are bounded away from zero and satisfy the chord condition. Compare stage 481: with `lam = 0` and `1 < p < 2`, ownership concentrates instead.

## Open
- Power costs with `r > 1` when `lam(lam^(−r) − 1) ≥ 1`.
- Rates of convergence.

## Witness/NEGATIVE backfill
- `share_tendsto_witness`: mean-variance response `g k = k / (1 + 2k²)` (`v = 2 > κ = 1`), `lam = 1/2`, `u = ![1, 3]`; `Bounded` composed from `risk_bounded`, then `share_tendsto` applied.
- `share_tendsto_NEGATIVE`: same `lam`/`L`/`gmin`/`gmax`/`u` with named `Bounded.lower` dropped at `g = 0` (other `Bounded` fields retained); holdings frozen, share stays `1/4`, not `1/2`.
- Composition: imported stage-476 `gstep`/`x`. The `lam (lam^(−r) − 1) ≥ 1` power region remains OPEN in this stage (stage 485 gives a trap example).
