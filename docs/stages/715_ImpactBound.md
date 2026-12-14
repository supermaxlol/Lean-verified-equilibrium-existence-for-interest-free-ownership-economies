# Stage 715 — ImpactBound

Status: PROVED

File: [`formal/ImpactBound.lean`](../../formal/ImpactBound.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 2 linter warnings, not errors).

C1: how far the rate moves under small price impact (708's open item).

## Results
1. `obj_eq`, `exists_opt`: closed form of 708's objective; an optimal rate exists on [0,1].
2. `rate_band`: for `0 < W ≤ 1` every optimal rate satisfies `1/2 ≤ κ* ≤ 1/2 + W/8`. As price impact vanishes the rate tends to the price-taking 1/2, at most linearly in W.
