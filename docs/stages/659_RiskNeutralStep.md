# Stage 659: risk-neutral households in the stage 517 step

Status: PROVED

File: [`formal/RiskNeutralStep.lean`](../../formal/RiskNeutralStep.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 19 linter warnings, not errors).

Stage 517 covers CRRA with δ > −1 and lists risk neutrality as not covered. At δ = −1, household k's log certainty equivalent is the log of its expected wealth under its own beliefs. Household k has savings B k > 0 (517's consumption split is unchanged). It buys holdings z ≥ 0 of the issues j to maximise log Σ_j v k j z_j subject to Σ_j q_j z_j ≤ B k. Here v k j = Σ_s π_k(s) R(s, j) ≥ 0 is k's expected payoff per unit of issue j. Each issue is in unit supply. This is a linear Fisher market.

- **(i) `eg_exists`.** The Eisenberg–Gale objective F(x) = Σ_k B_k log u_k(x) has a maximiser over feasible allocations, and every u_k is positive there. The proof restricts to the compact set where every u_k ≥ η, with η chosen so that any allocation below it is worse than the equal split.
- **(ii) `transfer` and `unsold`.** First-order conditions use one-sided derivatives along feasible directions, as in stage 655:
  - a holder of j has the highest weighted marginal value B_k v_kj / u_k;
  - an issue with spare supply is valued by nobody.
- **(iii) `equilibrium`.** Set q_j = max_k B_k v_kj / u_k. Then:
  - every market clears;
  - every price is positive;
  - every household spends exactly B_k;
  - every household's holding maximises expected wealth among the holdings it can afford.

Assumptions: every household values some issue, and every issue is valued by some household.

What this closes: the "risk neutrality not covered" limit of 517, for the case where all households are risk-neutral.

Not claimed:
- uniqueness of prices (a known Eisenberg–Gale fact, not formalised here);
- markets that mix risk-neutral and risk-averse households;
- the other 517 limits (later transfers not foreseen; other utilities).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 663, 674: price uniqueness (663/674), mixed risk-neutral/averse markets (663).
- Whatever the list does not cover stays OPEN.
