# Stage 660: saving that foresees later transfers, for any CRRA δ > −1

Status: PARTIAL

Scope check: Says it removes 517's limit, but the step exists only given assumed continuity of savings in A. The claims below are limited to what the Lean states.


File: [`formal/ForeseenTransfers.lean`](../../formal/ForeseenTransfers.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 9 linter warnings, not errors).

Stage 517 gets the closed form c = y/(1+γ) because the log certainty equivalent `Val` is log-homogeneous in wealth. A foreseen lump-sum transfer τ_s > 0 next period breaks this: wealth becomes R z + τ, which is no longer proportional to saving. This stage removes 517's limit "later transfers are not foreseen".

- **(i) `rpow_convex_neg`, `M_concave`, `L_concave`, `Llog_concave`.**
  - The CRRA certainty equivalent M(w) = (Σ π w^ρ)^{1/ρ}, with ρ = −δ < 1 and ρ ≠ 0, is concave on positive wealth vectors.
  - Proof: M is homogeneous of degree one and its upper level set {M ≥ 1} is convex. The second fact uses that w^ρ is concave for 0 < ρ < 1 and convex for ρ < 0.
  - So L = log M is concave. The log case (δ = 0) is concave directly.
- **(ii) `opt_exists`, `saving_unique`.** These hold for any concave L that is continuous on positive vectors, with a foreseen τ > 0:
  - V(z) = log(y − q·z) + γ L(R z + τ) has an optimal portfolio, by the compact reduction of stage 654;
  - every optimal portfolio has the same saving q·z, by strict concavity of log.
- **(iii) `step_exists`.** If these unique savings are continuous in the anticipated aggregate (stage 651 `cont_of_unique`), the anticipated aggregate equals the realised one for some A, by stage 654 `cycle_fixed`.

Not claimed:
- uniqueness of the portfolio itself (only saving is unique);
- uniqueness of the step;
- continuity of the transfer in A, which is a hypothesis, as in 654.

The remaining 517 limits are "other utilities" and an elasticity of substitution between consumption now and wealth later other than one.
