# Stage 860 — SupermodularFundCompetition (Topkis/Milgrom–Roberts supermodular games and exact potential games)

Status: PROVED

File: [`formal/SupermodularFundCompetition.lean`](../../formal/SupermodularFundCompetition.lean) (8 audited declarations; imports Mathlib; ported and adapted from `PaperLib.GameTheory.Supermodular.{Basic,SupermodularGame,Topkis}` and `PaperLib.GameTheory.PotentialGame`, The PaperLib contributors, Apache 2.0 license, with competing-fund bridges). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

## Why this stage

Provides strategic equilibrium existence, extremal-equilibrium lattice structure, and best-response dynamics for competing mutual-protection and co-investment ownership funds with strategic complementarities.

## Proved

- **Topkis monotonicity and Milgrom–Roberts supermodular game theory** (`IsBestResponseOn.inf_mem_and_sup_mem`, `IsSupermodularGameOn.exists_least_greatest_isNashEquilibriumOn_Icc`, `IsSupermodularGameOn.tendsto_simultaneousBR_of_unique`, `IsSupermodularGameOn.tendsto_alternatingBR_of_unique`).
- **Exact vs. weighted potential games separation** (`exists_nontrivial_isWeightedPotentialOn_not_exists_isExactPotentialOn`).
- **Competing ownership-fund bridges** (`competing_funds_extremal_equilibria`, `competing_funds_unique_br_convergence`, `co_investment_funds_supermodular_and_potential`): prove least and greatest Nash equilibria on strategy boxes, global simultaneous and alternating best-response convergence whenever equilibrium is unique, and simultaneous supermodularity + exact potential structure for symmetric co-investment ownership funds.

## Not claimed

- Uniqueness of Nash equilibrium under strategic complementarities in general (multiple equilibria form a complete lattice bounded by `xLeast ≤ xGreatest`).
