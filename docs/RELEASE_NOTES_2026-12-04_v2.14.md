# Release notes — 4 December 2026 (v2.14)

Extends v2.13 (672 modules, 4,693 audited declarations) with Stages 829–831. No earlier module is changed.

- Modules: 675 (was 672). Audited declarations: 4,701 (was 4,693).
- Fresh build: the whole library (675 modules) was built in CI before release: `Build completed successfully`,
  0 errors, **0 warnings**, no `sorryAx`, every audited declaration on `propext`, `Classical.choice` and `Quot.sound`
  only (`scripts/check_build_log.py`).

## What is new

v2.13 derived the constitution from stated primitives in one steady-state theorem (823), with four companion results
proved separately (824–827) and the energy-to-compute fund (807–817, 828) not connected to it. It also left the
capacity `C` and reserve `T` as a derived set. v2.14 closes these three points as far as they can be closed without
adding new primitives.

| Item | v2.13 | v2.14 |
|---|---|---|
| Capacity `C`, reserve `T` | a derived set, choice left open | under the every-path criterion `C = Lmax` is forced and best; the reserve is never drawn (829) |
| Companions 824–827 | proved separately | in one theorem with the 806 constitution (830) |
| Energy fund and constitution | separate | one state: capacity follows 812, its home dividend is the constitution's inflow, date by date (831) |

- **829 `ReserveChoice`.** A constant excess accumulates without bound, so no finite reserve makes up for a
  capacity below the largest claim: `(C, T)` pays every claims path in `[0, Lmax]` at every date exactly when
  `C ≥ Lmax`. With the 806 payout `I − C`, `C = Lmax` is the unique best covering capacity.
- **830 `JointConstitution`.** One economy with any continuous evidence technology, members of different patience,
  other second-date income and repeated claims: there is a test `σ*` stopping false claims and maximising the net
  productive inflow `n`, a return `R*` with `(R* − 1) S(R*) = n` at which every member's contribution is optimal, a
  tranche price every member accepts, and the 806 constitution with `C = Lmax`, paying every claims path in full.
- **831 `EnergyConstitution`.** The project's capacity follows `K(t+1) = (1 − δ_t + r* y) K_t` at `r* = δ̄/y`; the home
  dividend `(1 − β)(1 − r*) y K_t` feeds the constitution, set once at the guaranteed inflow. On every depreciation
  path below `δ̄` and every claims path in `[0, Lmax]`, at every date: capacity stays at least `K₀`, all claims are
  paid, members receive at least the guaranteed payout, and the investor's claim never exceeds revenue.

## What is still given (stated plainly)

- The every-path payment criterion (829). A capacity below `Lmax` is reasonable only with a stated tolerance for
  unpaid paths; that tolerance would be a primitive.
- In 831: the cash yield `y` of the energy use, the foreign share `β` and the contributions `S`. 813 and 815 derive
  related quantities, but not inside this theorem.
- 830 and 831 are two theorems, not one.
- The welfare objective; prices and exchange rates; the primitives of 823.

## Not claimed

- In 830, `σ*` is shown to maximise net inflow, not member welfare (with other income the return need not be unique).
- Uniqueness of `σ*` or `R*`; a transition between steady states; market clearing across funds.
- No model derives everything from nothing: endowments, patiences, technology, the evidence technology, the claims
  law, the payment criterion and the welfare objective are stated. Nothing here shows that the arrangement works as a
  real institution.
