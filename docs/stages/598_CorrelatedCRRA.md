# Stage 598: CorrelatedCRRA

Status: PARTIAL. Different beliefs with incomplete markets and different γ across households remain OPEN.

File: [`formal/CorrelatedCRRA.lean`](../../formal/CorrelatedCRRA.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 7 clean audits, no sorryAx; 3 linter warnings, not errors).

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

## Witness and NEGATIVE

Witness: `root_exists_witness`.
Two states, probabilities `![1/4, 3/4]`, one project paying `![0, 3]`
(joint failure in state `0`), `W = 28/19`, `e = -1`.
Every hypothesis of `root_exists` is checked, and `root_exists`,
`sum_price`, `optimal`, `price_cov` and `aggregate_discount` are
applied by name at the root it gives.

NEGATIVE: `root_exists_h0_drop_NEGATIVE`.
Same probabilities, wealth and `e`, but the project pays `2` in both
states, dropping the named hypothesis `h0 : D X s0 = 0`; the other
hypotheses are retained.
The clearing function is `(m + 10/19) * (m + 2)^(-2) > 0` on
`(0, 28/19)`, so no clearing cash level exists there.

Limits: one project and two states in both. Label unchanged:
PROVED for the stated results, PARTIAL as programme scope,
different beliefs with incomplete markets and different γ across
households remain OPEN as above.
