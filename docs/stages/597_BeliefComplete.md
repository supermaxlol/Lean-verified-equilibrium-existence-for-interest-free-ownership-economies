# Stage 597 — BeliefComplete

Status: PROVED

File: [`formal/BeliefComplete.lean`](../../formal/BeliefComplete.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx; 4 linter warnings, not errors).

Households with different beliefs π_i, endowment shares θ_i, log utility, one claim per state (complete markets),
aggregate output Y_s > 0. Log demand x*_s = w π_s / q_s is optimal (log x ≤ x − 1) and spends w. At state prices
q_s = π̄_s / Y_s, π̄ = ∑ θ_i π_i (wealth-weighted average belief), demands sum to Y_s in every state, total output is
worth one (so wealth = endowment value), and π̄ is a probability vector. The prices equal those of one log household
with belief π̄: stages 595–596 apply with π̄, so correlated projects are priced as there under the average belief.

Still OPEN: different beliefs with incomplete markets (fewer projects than states), CRRA.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 599, 602: pricing part.
- Whatever the list does not cover stays OPEN.
