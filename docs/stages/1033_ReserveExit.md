# Stage 1033: ReserveExit (protection reserves with exit at net asset value)

File: [`formal/ReserveExit.lean`](../../formal/ReserveExit.lean) (16 audited declarations; imports Mathlib, `LossReserve`). Backfill status: **not compiled** in this round; no CI verdict in evidence for the added declarations.

Stage 689 (`Reserves`) carried a protection reserve across dates. Stage 818 (`LossReserve`) derived
the least reserve target from the loss law, and Stage 829 (`ReserveChoice`) showed that a reserve
covers every path only if capacity reaches the largest claim. None of them let holders leave. Here
holders may exit at net asset value (NAV), and the reserve must pay both claims and exits.

**Setting.** Amounts are shares of the fund's assets at the start of a date. A share `ρ` is held
as a liquid reserve, the rest `1 - ρ` in productive assets carried at book value. Claims (losses)
of `ℓ` are paid from the reserve. NAV is then `1 - ℓ`. A share `e` of units exits and is owed
`e (1 - ℓ)` in cash. The date is `Honoured` when the reserve pays the claims and then the exits:
`ℓ ≤ ρ` and `e (1 - ℓ) ≤ ρ - ℓ`.

**One date.**

* `honoured_iff`: the date is honoured exactly when `ρ ≥ e + (1 - e) ℓ`.
* `need_mono`: this need rises in both the exit share and the loss.
* `guarantee`: with exits at most `ē ≤ 1` and losses at most `ℓ̄ ≤ 1`, the reserve share
  `ρ* = ē + (1 - ē) ℓ̄` honours every exit and every loss within the bounds.
* `sharp`: any `ρ < ρ*` fails at `e = ē`, `ℓ = ℓ̄`. So `ρ*` is the least such reserve.
  `rstar_bounds`: `1 - ρ* = (1 - ē)(1 - ℓ̄)`, so `ρ* ∈ [0, 1]`.
* `exit_neutral`: an honoured exit leaves the stayers' value per unit at NAV. Exit moves no value.

**The run when the reserve is short.** Productive assets sold before they pay fetch `φ < 1` per
unit of book value (`fireStay`).

* `run_incentive`: if exits exceed the cash left after claims, honouring them at NAV forces a
  fire sale, and the stayers' value per unit falls strictly below NAV. Exiting at NAV strictly
  beats staying, so every holder prefers to exit first.
* `full_run_fails`: if every holder exits, the fund cannot pay NAV whenever `ρ < 1` and
  `φ < 1`.
* `example_run` (**NEGATIVE**): `ρ = 1/10`, `ℓ̄ = 1/20`, `ē = 1/5`, `φ = 1/2`. Then
  `ρ* = 6/25 > ρ`, the date is not honoured, and stayers get `31/40` per unit against a NAV of
  `19/20`.

**Bridge to Stage 818.** `states_iff`: with losses `ℓ ω ∈ [0, 1]` over finitely many states and
`0 ≤ ē < 1`, every state is honoured exactly when `ρ ≥ ē + (1 - ē) T*`, where `T*` is Stage 818's
least target `tstar ℓ 0` (`LossReserve.full_iff`). At `ē = 0` the bound is Stage 818's target.

**Dynamics.**

* `rebalanced_every_date`: if the reserve is restored to the share `ρ ≥ ρ*` of NAV at the start of
  each date, every date of every path within the bounds is honoured. `nav_closed`: NAV then
  evolves as `V_t = V_0 Π_{i<t} (1 - e_i)(1 - ℓ_i)`.
* `drains`: without restoring, a steady exit share `e ∈ (0, 1]` with no losses and productive
  assets `K > 0` drains the cash. `cash_closed`: `c_t + K = (1 - e)^t (c_0 + K)`. Some date's
  exits then exceed the cash.

**Backfill.** `witness_1033` applies `guarantee` by name at `ē = 1/5`, `ℓ̄ = 1/20`,
`ρ = 6/25`. `negative_1033_drop_hρ` drops the named hypothesis `hρ : rstar eb ℓb ≤ ρ` at
`ρ = 1/10`: the boundary date is not honoured (`sharp`). Qualified `#print axioms` added for
both; not compiled, no CI verdict in evidence. Label aligned with the formal header
(**PROVED**, run **NEGATIVE**); no mismatch, no upgrade.

Status: **PROVED** for the claims above (the run is a **NEGATIVE** result for reserves below
`ρ*`).

## Not claimed

Bounds on exits and losses are given, not derived from holder choice or a
loss law (Stage 818 derives the loss bound). Restoring the reserve between dates assumes that
productive assets convert to cash at book value in normal times. Partial suspension of exits,
gates, and exit fees are not covered. The fire-sale price `φ` is a primitive.
