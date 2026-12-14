# Stage 709 — CostFloor

Status: PROVED

File: [`formal/CostFloor.lean`](../../formal/CostFloor.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 2 linter warnings, not errors).

688's open item: the investment floor when EVERY project has positive unit cost. 688's note said this holds "only above a threshold"; that was too pessimistic. In equilibrium, savings must be spent on new units (`budget_sum`), so investment cannot stop while savings are positive.

## Results
1. `qX_le`: off capacity, q_j X_j ≤ c_j X_j + X_j²/θ_j.
2. `cap_floor`: ΣX ≥ min(ΣS/(2 cm), min(θ0 cm, K0)), with cm = highest unit cost.
3. `sav_step_cost`, `self_sustaining_cost`: if a(1 + μ/(2cm)) ≥ 1, aggregate savings never fall below min(ΣS_0, 2cm·min(θ0 cm, K0)) > 0, along every path.

## Correction to 688's note
The "threshold" caveat is removed: 688's floor holds for all savings levels without a costless project, with constants from the highest unit cost.
