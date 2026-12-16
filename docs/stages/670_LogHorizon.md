# Stage 670: saving with a long horizon (510's limit "utility looks one period ahead")

Status: PROVED

File: [`formal/LogHorizon.lean`](../../formal/LogHorizon.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 2 linter warnings, not errors).

Stages 509, 510 and 517 value consumption now plus the log certainty equivalent of next period's wealth. Here the household plans over n periods with discount factor β > 0. A plan chooses consumption and a portfolio z ≥ 0 at every history and wealth level, subject to c + q·z ≤ W. Final wealth is valued by log. Prices, payoffs and state probabilities are the same each period (i.i.d. states). ℓ is the best expected log return per unit spent, attained by z* (from 536/660/666).

- **(i) `split`, `step_bound`, `step_attained`.** The one-period problem log c + γ·E log(R·z) has value (1+γ) log W + K(γ). It is reached by c = W/(1+γ) with the rest held in z*.
- **(ii) `plan_bound`.** Every feasible plan over n periods has value at most a_n·log W + b_n, where:
  - a_n = 1 + β + … + βⁿ;
  - b_{n+1} = β·b_n + K(β·a_n).
- **(iii) `policy_value`.** The plan "consume W/(1 + β·a_n) and hold the rest in z*" is feasible and reaches the bound, so it is optimal.
- **(iv) `rate_limit`.** For β < 1, the consumption rate tends to 1 − β as the horizon grows.

**Consequence:** a household that looks n periods ahead behaves exactly like the one-period household of 509/510/517 with γ = β·a_n. Its portfolio is the same z*; only the consumption rate changes. The infinite-horizon limit is γ = β/(1−β). So for log utility with i.i.d. states, looking one period ahead loses no generality, and 510's cycle carries over with γ replaced by β·a_n.

**Not claimed:** infinite-horizon optimality as a separate theorem (only the limit of the finite-horizon rates); time-varying prices or Markov states; other utilities.

Update (Stage 1116): infinite-horizon optimality of the rate `1 - β` is now a separate theorem, for any deterministic positive return path.
