# Stage 671: long-horizon log saving with time-varying prices and dependent states (670's open items)

Status: PROVED

File: [`formal/LogHorizonHist.lean`](../../formal/LogHorizonHist.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 1 linter warning, not errors).

This is stage 670 with every input allowed to depend on the history of past states: probabilities, payoffs, prices, and the best log return per unit spent with its portfolio z*. That covers time-varying prices (the history length is the date), Markov states, and any other dependence that does not react to the household's own plan.

- **(i) `plan_bound`.** Every feasible plan over n periods is worth at most a_n·log W + b_n(h). Here a_n is the same as in 670, and b_{n+1}(h) = β·Σ_s π_h(s)·b_n(s::h) + K(ℓ_h, β·a_n).
- **(ii) `policy_value`.** The plan "consume W/(1 + β·a_n) and hold the rest in z*(h)" is feasible and reaches the bound, so it is optimal.

**Consequence:** the consumption rate does not depend on prices, payoffs or beliefs, so 670's limit 1 − β applies unchanged. Only the portfolio follows the current environment.

**Not claimed:** environments that react to the household's own plan; other utilities.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 695, 708: reacting environments (695/708); other utilities OPEN.
- Whatever the list does not cover stays OPEN.
