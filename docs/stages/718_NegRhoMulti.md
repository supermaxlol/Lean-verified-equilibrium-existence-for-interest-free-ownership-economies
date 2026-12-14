# Stage 718 — NegRhoMulti

Status: NEGATIVE

File: [`formal/NegRhoMulti.lean`](../../formal/NegRhoMulti.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

C4: saving uniqueness for ρ < 0 with return elasticity below −1 (706's open item).

## Results
1. `two_fix`: one household, `ρ = −1`, `W = 2`, an explicit decreasing return `m(S)`: saving levels S = 1 and S = 3/2 are BOTH fixed points. NEGATIVE: uniqueness fails.
2. `least_saving`, `greatest_saving`: the aggregate saving map is monotone, so least and greatest saving fixed points exist (714's Tarski lemma); a canonical selection.
