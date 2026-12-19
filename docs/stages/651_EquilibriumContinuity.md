# Stage 651: EquilibriumContinuity

Status: PARTIAL

Scope check: Answers yes, assumption removed, but replaces it with uniqueness, closed graph and compact range hypotheses. The claims below are limited to what the Lean states.


File: [`formal/EquilibriumContinuity.lean`](../../formal/EquilibriumContinuity.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 2 linter warnings, not errors).

**Question:** Stage 645 (BeliefVote) assumes that incomes and voting weights move continuously with the anticipated design τ. Can that assumption be removed?

**Answer:** Yes, by using uniqueness of equilibrium.

- `closed_graph_cont`: a map into a compact Hausdorff space whose graph is closed is continuous. The proof uses `isClosedMap_fst_of_compactSpace`.
- `cont_of_unique`: suppose the equilibrium set is closed, each τ has exactly one equilibrium outcome, and all outcomes lie in one compact set. Then the outcome moves continuously with τ.
- `foreseen_vote_unique`: stage 645's conclusion holds with continuity replaced by these three conditions.

**Checking the conditions for stage 516 (on paper):** payoffs are `(1−τ)D0 + τD1`.
- *Uniqueness:* state wealth is unique (`mixed_unique`), and holdings are unique when payoff columns are independent (`hinj`).
- *Closed set:* the conditions in `CEq` are finitely many equalities and weak inequalities in functions that are continuous wherever wealth is positive.
- *Compact range:* holdings lie in [0, K] and prices lie in the bounded supply-inverse range. Wealth is bounded above by output, and bounded below by 516's interior bound uniformly in τ, because that bound is continuous in the payoffs.

**Closes:** the continuity input that 645 left as a hypothesis. Together with 645, prices anticipate a share-weighted majority vote on design when owners hold different beliefs and risk aversions.

**Not claimed:** a Lean proof of the 516 closed-graph and compact-range conditions.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 722, 724, 729: closed graph + compact range in Lean (B3).
- Nothing in this note stays OPEN.
