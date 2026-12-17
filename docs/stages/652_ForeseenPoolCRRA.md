# Stage 652: ForeseenPoolCRRA

Status: PARTIAL. The equilibrium graph, closed graph and compact range are supplied. Constructing that graph from Stage 524 primitives remains OPEN. No concrete witness for the supplied graph is added in Batch H.

File: [`formal/ForeseenPoolCRRA.lean`](../../formal/ForeseenPoolCRRA.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 1 linter warning, not errors).

**Question (524 limits; 554 OPEN):** In stage 524, can households foresee the pooling rate when they buy, if their beliefs and risk aversions differ?

**Answer:** Yes. `foreseen_pool_of_supplied_equilibrium_graph` gives an anticipated rate τ ∈ [0, 1] that is an equal-weight median of the favourite rates of households who anticipate τ. With single-peaked values, no other rate beats it in a one-household-one-vote majority (stage 494). So the rate households anticipate when they buy is the rate they then vote for.

The two inputs stage 554 left open are now covered:
- **Strict concavity** of each household's value in its chosen rate, for every δ > −1: stage 585, used through 645's `holder_strict`. This needs the household's pre-pool income to differ from the mean in some state it thinks possible.
- **Continuity** in the anticipated rate: stage 651, which derives it from a unique equilibrium, a closed equilibrium set and a compact range.

**Not claimed:**
- Uniqueness of the foreseen rate.
- Households whose income equals the mean in every state they think possible are indifferent; they are excluded by `hdiff`.
- The 516 closed-graph and compact-range conditions are checked on paper only (see 651).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 653, 658, 667, 722, 724, 729: foreseen rate is undefeated (653), tie rule (667), 516 closed-graph/compact conditions (B3); uniqueness generic only.
- Whatever the list does not cover stays OPEN.
