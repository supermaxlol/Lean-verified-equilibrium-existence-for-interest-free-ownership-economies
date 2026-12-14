# Stage 831 — EnergyConstitution (the energy-to-compute fund inside the constitution, date by date)

Status: PROVED

File: [`formal/EnergyConstitution.lean`](../../formal/EnergyConstitution.lean) (1 theorem; imports EnergyFundFeasible, ReserveChoice). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 1 audited declaration using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

828 states the energy fund alone; 823 and 830 state the constitution with a constant dividend. Here the
constitution's productive inflow is the energy project's home dividend, and both evolve on one state.

- The state is the project's capacity `K t`. It follows 812 at the retention `r* = δ̄/y`:
  `K (t + 1) = (1 − δ t + r* y) K t` for any depreciation path `δ t ≤ δ̄`.
- The project pays out `(1 − r*) y K t`; the foreign investor takes the share `β ∈ [0, 1]` (813–814), so the home
  dividend is `D t = (1 − β)(1 − r*) y K t`.
- Members contribute `S`. The constitution is set once, at the guaranteed inflow `I₀ = S + D_f` with
  `D_f = (1 − β)(y − δ̄) K₀`, capacity `C = Lmax` (829) and a reserve `T > 0`. Dividend above `D_f` is passed through
  to members when it arrives.

## Proved

- **`energy_constitution`.** With `0 < y`, `δ̄ ≤ y`, `K₀ ≥ 0`, `β ∈ [0, 1]` and `Lmax < I₀`, on every depreciation path
  below `δ̄` and at every date:
  1. capacity never falls below `K₀`, and the home dividend never falls below `D_f`;
  2. the constitution has fund `I₀ + T` and capacity `Lmax`, and every claims path in `[0, Lmax]` is paid in full at
     every date;
  3. members receive `S + D t − Lmax`, never less than `I₀ − Lmax`;
  4. the investor's claim `β R` never exceeds revenue `R`, so the project never defaults.

## Not claimed

- The cash yield `y` is a primitive here: 815–816 choose how energy is used, but the yield of that use is not
  derived from it in this theorem.
- The investor share `β` is taken as given in `[0, 1]` (813 derives the least share for a required foreign receipt);
  the contributions `S` are not the 830 fixed point in this theorem (830 and 831 are not yet one statement).
- Prices and exchange rates are exogenous; there is no market clearing across funds; no transition between steady
  states.
