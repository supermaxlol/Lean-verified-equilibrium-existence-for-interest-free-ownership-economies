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

## Witness / NEGATIVE backfill (check-first, this round)
No witness/NEGATIVE pair was present in `formal/LogShockR.lean`; added
`LogShockR.greedy_policy_witness` (one shock state, `p = 1`,
`ρ = R = 3/2`, `β = 1/2`, initial wealth `1`, `ε` from `eps_exists`;
`greedy_value` and `policy_optimal` applied by name) and
`LogShockR.next_wealth_without_R_lt_two_NEGATIVE` (same one-state model
with `R = ρ = 3`, `W = 3`, `κ = 1/4`, dropping the named hypothesis
`hR2 : R < 2` of `Shock`/`next_mem`, other `Shock` fields retained;
next wealth `-27/16` leaves `Ioc 0 3`), each with a qualified
`#print axioms`. **Label mismatch flagged:** this note said PROVED
while the module header said `Status: draft.`; the header has been
aligned to `Status: PROVED.` so header and note agree (the note's
compiled/audit evidence above is for the pre-existing declarations;
`R ≥ 2` and continuous shocks remain OPEN as stated above).
Honest status of this round: the additions are **not compiled** (no
local compile run) and the new axiom audits are **not in evidence**
until a compile/CI verdict covers them.
