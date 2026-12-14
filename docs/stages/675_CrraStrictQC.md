# Stage 675: CRRA certainty equivalents are strictly quasi-concave (removes 674's on-paper step)

Status: PARTIAL

File: [`formal/CrraStrictQC.lean`](../../formal/CrraStrictQC.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 4 linter warnings, not errors).

- **(i) `strictQC_of_ce` (general).** Suppose:
  - payoffs `pay R z` are injective (independent columns);
  - the value is a certainty equivalent, φ_k(M_k z) = U_k(pay R z), with φ_k monotone;
  - U_k is strictly midpoint-concave on a midpoint-closed set of payoff vectors that contains pay R z whenever M_k z > 0.

  Then `StrictQC` (674) holds.
- **(ii) `EU_mid`.** Expected CRRA utility Σ_s π_s ut_δ(a_s), with all π_s > 0 and curvature δ > −1 (relative risk aversion 1 + δ, log at δ = 0), is strictly midpoint-concave on strictly positive payoffs. This follows from 585 `ut_strict`, state by state.
- **(iii) `crra_strictQC`.** CRRA certainty equivalents satisfy `StrictQC`, given positive payoffs in every state wherever the value is positive. That condition is automatic for relative risk aversion ≥ 1.
- **(iv) `crra_prices_unique`.** With 674: CRRA Fisher markets with independent payoffs have unique equilibrium holdings and unique prices.

**Not claimed:**
- Holdings with a zero-payoff state when relative risk aversion is below 1.
- Concavity, homogeneity and differentiability of the CRRA certainty equivalent; these are hypotheses, as in 662/674.
