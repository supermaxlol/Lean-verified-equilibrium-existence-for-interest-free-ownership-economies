# Stage 766 — LogShockR: The 746 theorem on `(0, R]` for `1 ≤ R < 2`

Status: PROVED

File: [`formal/LogShockR.lean`](../../formal/LogShockR.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 3 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Lean module: `LogShockR` (imports `ShockRange`, `StochasticInfinite`).

## Statement
This re-instantiates 746 (log saver with shocks, infinite horizon, history-dependent policies) on the state space
`(0, R]` with `1 ≤ R < 2`. Shocks satisfy `0 < ρ ≤ R`, and the next state `g(W, κ) ρ` stays in `(0, R]` (`next_mem`, via
`ShockRange.g_le_one`). Write `ℓ = log(2 − R) ≤ 0`. Then:
- `bell_all`: the clamped value equals the true value everywhere.
- `policy_optimal`: no policy beats `v*`.
- `greedy_value`: the greedy stationary policy attains `v*`.

All constants (`Rb`, `Uc`, `Rh`, `Kc`) are explicit functions of `R`.

## What changes from 746
- The upper tail bound is `E βⁿ log Wₙ ≤ βⁿ log R` (`ET_le_EL`). In 746 it was `≤ 0`.
- The lower bound uses `g ≥ z(2 − R)`, which gives the constant `log(ε(2 − R)ρ_low)` in `EL_lower`.
- `ustar_ge` carries `ℓ` through the bounds.

## Limits
- `R ≥ 2` stays OPEN: the lower bound `g ≥ z(2 − R)` degenerates.
- Shocks with infinitely many values (continuous distributions) stay OPEN. They need a measurable selection and an
  integral in place of the finite sum.

## Status
PROVED. `LogShockR.lean` is Lean-clean: 0 errors, 0 `sorryAx`, 3 audited statements. Confirmed by the release CI build. R ≥ 2 stays OPEN.
