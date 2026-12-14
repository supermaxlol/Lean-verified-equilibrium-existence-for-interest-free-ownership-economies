# Stage 863 — OwnershipFundCore (cooperative Core stability, Shapley value, and Contribution-Based Allocation)

Status: PROVED

File: [`formal/OwnershipFundCore.lean`](../../formal/OwnershipFundCore.lean) (7 audited declarations; imports Mathlib; ported and adapted from `PaperLib.GameTheory.{CooperativeCore,ShapleyValue,EquitableAllocation}`, The PaperLib contributors, Apache 2.0 license, with mutual-fund Core bridges). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

## Why this stage

Formalises multi-member coalition-proof stability (Gillies' Core), efficient symmetric surplus attribution (Shapley value), and minimum-spread Contribution-Based Allocation (CBA) for mutual-protection ownership funds.

## Proved

- **Cooperative Core, Shapley value, and CBA existence** (`nonempty_coreSet_of_isSupermodularGame`, `isEfficient_shapleyValue`, `shapleyValue_eq_of_symmetric`, `exists_isCBAFeasible_iff_coreSet_nonempty`, `exists_isCBAOptimal_of_singleton_nonneg`).
- **Supermodular mutual-fund bridge (`supermodular_fund_core_shapley_cba`)**: proves convex compact nonempty Core (immune to every seceding sub-coalition), efficient Shapley value, and existence of a spread-minimising CBA-optimal core allocation for every grounded supermodular fund game with nonnegative standalone values and positive contribution weights.
- **Sharp governance limit (`majority_blocking_empty_core_limit`)**: without supermodularity, the grounded 3-member majority game has empty Core (`coreSet majorityGame3 = ∅`).

## Not claimed

- Nonempty Core for arbitrary non-supermodular or majority-voting surplus rules.
