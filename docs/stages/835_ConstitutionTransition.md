# Stage 835 — ConstitutionTransition (time-varying primitives and the transition between steady states)

Status: PROVED

File: [`formal/ConstitutionTransition.lean`](../../formal/ConstitutionTransition.lean) (7 theorems; imports ReserveChoice, ConstitutionEquilibrium). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 7 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

829 fixes one claims bound `Lmax`. Here the bound `Lb t` and the inflow `I t` may change from date to date and
capacity `C t` is chosen date by date. `coversTV Lb C T` means every claims path with `0 ≤ L t ≤ Lb t` is paid in
full at every date, drawing on the reserve `T` for the excess `L t − C t` (826).

## Proved

**`coversTV_of_le`.** Capacity at least the bound at every date covers, with any reserve, and the reserve is not
drawn.

**`covers_of_gap_sum`.** If the cumulative gap `Σ_{s<t+1} max(Lb s − C s, 0)` stays within `T` at every date, the
constitution covers: the reserve pays for capacity that lags the bound.

**`persistent_gap_fails`.** If from some date on capacity stays at least `a > 0` below the bound, no finite reserve
covers. In the long run capacity must follow the bound.

**`phase_in`.** Transition from a steady state with bound `L0` to one with a higher bound `L1`, effective at date
`t0`. Keeping the old capacity for `k` more dates covers exactly when `k (L1 − L0) ≤ T`. The reserve buys a
phase-in of at most `T/(L1 − L0)` dates, during which members keep the higher payout `I − L0`.

**`constitution_tv`.** At every date, the closed-form constitution of 806 with capacity `C t < I t` has claims cap
`C t` and pays members `I t − C t`.

## Not claimed

- Which phase-in length is best (it depends on the members' discounting).
- Paths of the energy capacity between steady states (812 covers own-funded capacity under a depreciation bound).
