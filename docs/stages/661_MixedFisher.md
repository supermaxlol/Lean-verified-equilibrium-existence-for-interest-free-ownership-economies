# Stage 661: risk-neutral and risk-averse households in one market

Status: PARTIAL

File: [`formal/MixedFisher.lean`](../../formal/MixedFisher.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 18 linter warnings, not errors).

Stage 659 left open markets that mix risk-neutral and risk-averse households. In this stage, household k spends savings B_k > 0 on holdings z ≥ 0 of unit-supply issues. It values them by log M_k(z), where M_k is any certainty equivalent with these properties:
- continuous and nonnegative;
- concave, with supergradients g_k;
- homogeneous of degree one.

Two cases in the programme have this form:
- risk neutral, M_k(z) = v_k·z (stage 659);
- CRRA with δ > −1, M_k(z) = (Σ π_k (Rz)^{−δ})^{−1/δ}. It is concave by stage 660 `M_concave` and homogeneous by stage 660 `M_smul`.

So households with different risk attitudes and different beliefs trade in the same market.

- **(i) `euler`.** Homogeneity gives Σ_j g_kj z_j = M_k(z).
- **(ii) `eg_exists`.** The Eisenberg–Gale objective Σ_k B_k log M_k(x_k) has a maximiser at which every value is positive.
- **(iii) `transfer`, `unsold`.** These are the first-order conditions at the maximiser.
- **(iv) `equilibrium`.** Set q_j = max_k B_k g_kj / M_k. Then:
  - every market clears;
  - every price is positive;
  - every budget binds;
  - every household's holding maximises its certainty equivalent among affordable holdings (by the supergradient inequality and Euler's identity).

**Hypotheses** (in the `CE` structure): continuity, nonnegativity, homogeneity, supergradient, directional derivatives at points of positive value, nonnegative marginals, and M_k(1) > 0. Every issue must have positive marginal value for someone at feasible positive allocations.

For CRRA these hold where state wealth is positive. With risk aversion of at least one, positive value implies positive wealth. With risk aversion below one, the derivative hypothesis needs an Inada argument (on paper, not formalised).

**Not claimed:** price uniqueness.
