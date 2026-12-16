# Stage 435: long-run ownership convergence under mixed distribution rules

Status: PROVED

File: [`formal/ShareConvergence.lean`](../../formal/ShareConvergence.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 8 clean audits).

## Setup
- Each period, reinvested payouts create new units equal to a fraction `γ_t` of the units outstanding.
- The rate `γ_t` may follow any shock path. The only assumption is a lower bound `γ_t ≥ g0 > 0`.
- A fraction `lam` of the new units goes pro rata to existing holdings. The rest, `1 − lam`, is split equally among the `n` households.

## Results
- Shares still sum to 1 (`step_sum`).
- A share's distance from the equal share 1/n shrinks by the factor `ρ = (1 + γ lam)/(1 + γ)` each period.
- On **every** path, that distance is at most `ρ(g0)^t` times its starting value (`path_dev_bound`).
- If `lam < 1`, every share converges to 1/n, geometrically (`converges`). Concentration and exclusion do not persist.
- If `lam = 1` (pure ownership rights), shares never change (`pro_rata_fixed`). Any initial concentration persists forever.
- If `lam < 1`, a household that starts with nothing has a positive share after one period (`entry`).
- Trade-off with stage 432: a smaller `lam` gives faster convergence but a weaker reward for holding a stake.

## Not proved
- How households change their contributions in response to `lam`.
- That this reduced-form share law is composed formally with the `State` of stage 409. It is stated separately.
