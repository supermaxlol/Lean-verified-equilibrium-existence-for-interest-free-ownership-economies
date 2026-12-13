# Stage 1077: FactorAllocation (allocation across energy, land, labour and capital)

File: [`formal/FactorAllocation.lean`](../../formal/FactorAllocation.lean) (3 audited declarations; imports Mathlib, `ContingentOwnership`, `EnergyAllocation`, `LabourEquilibrium`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `factor_optimal`: with Cobb-Douglas output and factor prices `p i`, buying `α i / (∑ α) B / p i` of each factor is optimal.
* `factor_cost_shares`, `factor_budget`: spending shares are `α i / ∑ α` at any prices, and the bundle costs exactly `B`.

**Built on.** Stage 1045 (`share_optimal_1045`), Stage 815 (`energy_opt_815`, `energy_shadow_815`), Stage 1006 (`labour_1006`).

Status: **PROVED**.

## Not claimed

Factor prices that clear markets; here they are given.
