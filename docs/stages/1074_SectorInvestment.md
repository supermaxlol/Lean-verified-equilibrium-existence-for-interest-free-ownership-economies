# Stage 1074: SectorInvestment (investment allocation across sectors)

File: [`formal/SectorInvestment.lean`](../../formal/SectorInvestment.lean) (5 audited declarations; imports Mathlib, `ContingentOwnership`, `EnergyAllocation`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `log_allocation`, `log_shares_feasible`: with log returns `w j log x j`, the split `x j = w j / (∑ w) S` is optimal and uses exactly `S`.
* `log_more_savings`: more savings raise investment in every sector.
* `linear_le_best`, `linear_best_attained` (NEGATIVE for interior splits): with linear returns a corner is optimal.

**Built on.** Stage 1045 (`share_optimal_1045`), Stage 815 (`opt_815`, `shadow_815`, `exchange_815`).

Status: **PROVED**.

## Not claimed

Returns produced by an equilibrium of the sectors.
