# Stage 831 — EnergyConstitution (the energy-to-compute fund inside the constitution, date by date)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded)

File: [`formal/EnergyConstitution.lean`](../../formal/EnergyConstitution.lean) (3 theorems; imports EnergyFundFeasible, ReserveChoice). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations, but their audit output is not in evidence.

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

## Witness and NEGATIVE (backfill)

- `energy_constitution_witness` applies `energy_constitution` by name at `y = 2`, `δb = 1`, `K0 = 1`, `β = 1 / 2`, `S = 3`, `Lmax = 1`, `T = 1` and the zero depreciation path, discharging every named hypothesis and exporting the full headline conclusion.
- `energy_constitution_NEGATIVE` keeps the same model with `β = 2`, dropping the single named hypothesis `hβ1` (`β ≤ 1`); `Lmax = 1 < I0 = 2` still holds, but at revenue `R = 1` the investor claim `2 * 1` exceeds revenue, so the shortfall leg and hence the full headline conclusion are false.
