# Stage 1074: SectorInvestment (investment allocation across sectors)

File: [`formal/SectorInvestment.lean`](../../formal/SectorInvestment.lean) (12 audited declarations; imports Mathlib, `ContingentOwnership`, `EnergyAllocation`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `log_allocation`, `log_shares_feasible`: with log returns `w j log x j`, the split `x j = w j / (∑ w) S` is optimal and uses exactly `S`.
* `log_more_savings`: more savings raise investment in every sector.
* `linear_le_best`, `linear_best_attained` (NEGATIVE for interior splits): with linear returns a corner is optimal.

**Built on.** Stage 1045 (`share_optimal_1045`), Stage 815 (`opt_815`, `shadow_815`, `exchange_815`).

* `log_allocation_composition` (fix-brief alias round, PARTIAL integration): `log_allocation` composed with Stage 815's `opt_exists` (`opt_815`), applied in the proof; qualified `#print axioms` lines were also added for the four aliases. The witness is one sector (weight `1`, savings `1`, capacity `2`, energy budget `2`); the NEGATIVE drops the named hypothesis `hE` (`0 ≤ E`): budget `-1` admits no feasible allocation. `share_optimal_1045` is already applied inside `log_allocation`; `shadow_815` and `exchange_815` remain aliases not used in proofs.

Status: **PROVED**.

## Not claimed

Returns produced by an equilibrium of the sectors.
