# Stage 688 — IncomeFloor

Status: PARTIAL

File: [`formal/IncomeFloor.lean`](../../formal/IncomeFloor.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 3 linter warnings, not errors).

Stage 687 bounded aggregate savings from below by ASSUMING an income floor (`hInc`) and an investment floor (`hInv`). This stage derives both from the setup's primitives.

## Results
1. `budget_sum`, `surplus_eq`: total savings equal the value of new units (Σ S = Σ q_j X_j). So the surplus is savings minus real cost.
2. `agg_income_floor`: suppose every project, run under the worse of its two designs and after private losses (z ≥ z0), covers its cost at capacity with margin μ:
   `c_j + K_j/(2θ_j) + μ ≤ z0 · min(R_sj, B_sj)`.
   Then total income before the pools is at least Σ S + μ Σ X_j. Both pools only redistribute (680), so the same bound holds after them.
3. `price_floor`: suppose payoffs are ≤ Rm and capacities sum to ≤ Kt. Then every price is ≥ κ S_h for every household, where κ Rm Kt ≤ Σ_s π_hs R_sj. This comes from the Kelly first-order condition.
4. `invest_floor`: a project with zero unit cost gets new capacity X_j ≥ min(θ_j κ ΣS/N, K_j).
5. `sav_step_prim`: one period gives ΣS' ≥ a(ΣS + μ min(bΣS, K0)), with b = θ0 κ/N.
6. `grow_rec`, `self_sustaining`: if a(1 + μb) ≥ 1, aggregate savings never fall below min(ΣS_0, K0/b) > 0. This holds along every path and every sequence of states.

## What this closes
The income and investment floors are no longer supplied from outside. The condition a(1 + μb) ≥ 1 says that the saving propensity times the gross return on the marginal unit of the costless project, at small scale, is at least one.

## Not claimed
- ~~A floor when every project has a positive unit cost (thought to hold only above a threshold).~~ CLOSED by 709 (`CostFloor`): savings must be spent on new units, so investment cannot stop; the floor holds at every savings level.
- Primitive conditions on the effort and claims transforms themselves. The hypotheses are stated on the transformed payoffs `eco Q`, `altNet Q`, which the setup determines.
- A household-by-household floor. The bound is aggregate.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 709: investment floor when every project has positive unit cost.
- Primitive conditions on the effort and claims transforms, and a household-by-household floor, stay OPEN.
