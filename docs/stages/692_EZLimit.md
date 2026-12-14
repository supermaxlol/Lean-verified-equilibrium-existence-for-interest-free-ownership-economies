# Stage 692 — EZLimit

Status: PROVED

File: [`formal/EZLimit.lean`](../../formal/EZLimit.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

The infinite-horizon limit of 676's value coefficient A_n (676 open item).

## Results
1. Under the change of variable B = A^(1/(1-ρ)) the recursion is geometric: B' = 1 + k·B with k = (β m^ρ)^(1/(1-ρ)).
2. `B_limit`, `A_limit`: for k < 1, B_n → 1/(1−k) and A_n → (1−k)^(ρ−1).
3. `rate_limit`: the consumption rate converges to 1 − k; `rate_vanish`: for k ≥ 1 it tends to 0 (no finite-rate limit).
4. `BT_bound`, `rateT_floor`: dated bounds for horizon T, uniform in the starting date.

## Not claimed / OPEN
- Limits with time-varying m outside the log case (676's dated value handles finite horizons only).
