# Stage 598 — CorrelatedCRRA

Status: PROVED

File: [`formal/CorrelatedCRRA.lean`](../../formal/CorrelatedCRRA.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx; 3 linter warnings, not errors).

CRRA version of stage 595 (utility c^e/e, e = 1 − γ < 1, e ≠ 0; with 595 this covers every γ > 0).
Marginal utility g = (m + D)^(e−1). Clearing equation E[(m + D − W) g] = 0 has a root m ∈ (0, W): positive at m = W,
and below −1 at m1 = min(W/2, L^(1/(e−1))) with L = 2(B+1)/(pr(s0) W), B = E[D^e], using the per-state bound
(m + d − W)(m + d)^(e−1) ≤ d^e. Prices q j = E[X j g]/E[g] sum to W − m; one share of each project is optimal (tangent
bound `StateContingentCRRA.tangent`, stage 477, plus the first-order conditions); price = E[X j] + Cov(X j, g)/E[g];
aggregate discount ∑ q < E[D] strict by Chebyshev's sum inequality (g decreasing in D, strict between s1 and s0).

Still OPEN: different beliefs with incomplete markets; different γ across households.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 599, 602: pricing part.
- Whatever the list does not cover stays OPEN.
