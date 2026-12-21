# Stage 485: mixed payout does not always equalise under strongly convex costs

Status: NEGATIVE

File: [`formal/PowerTrap.lean`](../../formal/PowerTrap.lean). Status: **compiled** (full compile: 0 errors, 0 warnings, 8 clean audits, no sorryAx).

## Setup
This is the stage 476/479 mixed-payout dynamic. Household `i` keeps the fraction `k_i = lam + (1 − lam) x_i` of its own contribution's output. It adds `g(k_i)` to its holdings, where `g(k) = (bk)^r`. Stage 479 proved equalisation when `lam (lam^{−r} − 1) < 1`. The region `lam (lam^{−r} − 1) ≥ 1` was open.

## Results
- `ratio_invariant`: two households, with `g ≥ 0`. Suppose that `ρ x_0 ≤ x_1` (shares summing to 1) always implies `ρ g(k_0) ≤ g(k_1)`. Then `ρ w_0 ≤ w_1` holds at every date.
- `trap_condition`, `in_open_region`: with `g(k) = k^4` (`r = 4`, `b = 1`) and `lam = 1/10`, the condition holds with `ρ = 2`. At these values `lam(lam^{−r} − 1) = 999.9 ≥ 1`.
- `trap_share`, `trap_not_equalise`: starting from `u_1 ≥ 2u_0`, the leader's share stays at least `2/3` at every date, so the shares never converge to `1/2`.

## Reading
Stage 479's sufficient condition cannot simply be dropped. With strongly convex costs and a small equal-sharing weight, an initial lead persists. A larger `lam` restores equalisation (479).

## Open
- The exact boundary. A local calculation, not proved, suggests `r(1 − lam) = 1 + (n − 1) lam`.
- Whether persistent shares converge to an unequal limit.
- Rates of convergence.

## Witness/NEGATIVE backfill
- `trap_not_equalise_witness`: `u = ![1, 2]`; positivity and lead `2 * u 0 ≤ u 1` checked, `trap_share` composed (`2/3` bound every date), then `trap_not_equalise` applied.
- `trap_not_equalise_NEGATIVE`: same `g k = k^4`, `lam = 1/10`, with named lead hypothesis `h` dropped at equal start `u = ![1, 1]`; holdings stay equal, share stays `1/2` and does tend to `1/2`.
- Composition: imported stage-476/479 `gstep`/`kf`/`x`. Exact equalisation boundary remains OPEN as above.
