# Stage 1071: ProductionChains (equilibrium across production chains)

File: [`formal/ProductionChains.lean`](../../formal/ProductionChains.lean) (4 audited declarations; imports Mathlib, `MultiIssueEquilibrium`, `JointProduction`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `tier_total`: a chain of `n` tiers with coefficient `a < 1` needs `y (1 - a ^ n) / (1 - a)` in gross output.
* `chain_bounded`, `chain_tendsto`: the requirement stays below `y / (1 - a)` and tends to it.
* `deep_chain_unbounded` (NEGATIVE): with `a = 1` the requirement is unbounded.

**Built on.** Stage 408 (`joint_408`, `joint_dates_408`), Stage 414 (`multi_issue_414`).

Status: **PROVED**.

## Not claimed

Branching chains, or prices set between tiers beyond Stages 408 and 414.
