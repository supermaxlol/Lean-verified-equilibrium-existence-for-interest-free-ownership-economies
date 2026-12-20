# Stage 435: long-run ownership convergence under mixed distribution rules

Status: PROVED

File: [`formal/ShareConvergence.lean`](../../formal/ShareConvergence.lean). Status: **proved** (8 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 10 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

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

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage435_witness_converges` applies `converges` with `γ = 1`, `lam = 1/2`, `n = 3`, initial share `1/2`: the share converges to `1/3`.
* NEGATIVE: `stage435_negative_drop_lam_lt_one` drops `hl1` (`lam < 1`) in the same model: pure pro rata `lam = 1` keeps the share at `1/2`, so it does not converge to `1/3`.
* Hollow test: the witness conclusion is a limit of the share path, and the NEGATIVE is failure of that limit; neither restates a hypothesis.
* Composition: OPEN. The witness does not compose convergence with endogenous contribution responses to `lam` (stage 442) on the same path. Label unchanged: PROVED.
