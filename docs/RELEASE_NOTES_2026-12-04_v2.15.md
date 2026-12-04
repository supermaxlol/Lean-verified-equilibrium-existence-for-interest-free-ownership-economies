# Release notes — 4 December 2026 (v2.15)

Extends v2.14 (675 modules, 4,701 audited declarations) with Stage 832. No earlier module is changed.

- Modules: 676 (was 675). Audited declarations: 4,702 (was 4,701).
- Fresh build: the whole library (676 modules) was built in CI before release: `Build completed successfully`,
  0 errors, **0 warnings**, no `sorryAx`, every audited declaration on `propext`, `Classical.choice` and `Quot.sound`
  only (`scripts/check_build_log.py`).

## What is new: one theorem for the fund constitution and the energy-to-compute fund (832)

v2.14 left three inputs in Stage 831 (the cash yield `y`, the foreign share `β`, the contributions `S`) and kept 830
and 831 as two theorems. Stage 832 removes all three:

| Item | v2.14 (831) | v2.15 (832) |
|---|---|---|
| Cash yield `y` | given | value of the optimal energy allocation (815) |
| Foreign share `β` | given in `[0, 1]` | least share giving the investor its required receipt `Q` (813) |
| Contributions `S` | given | chosen by members at the return `R*` that includes the energy dividend (827) |
| 830 and 831 | two theorems | one theorem, `unified_constitution` |

## What is still stated rather than derived

The primitives (endowments, patiences, other income, technology, the evidence technology, claim parameters, energy
capacities, per-unit values and budget, the depreciation bound, starting capacity, the investor's required receipt,
the claims bound), the reserve `T > 0`, the every-path payment criterion and, for welfare statements, the welfare
objective. Any model states its primitives; these are the ones of this one.

## Not claimed

Uniqueness; welfare optimality of the test when members have other income; price formation for energy uses or
exchange rates; market clearing across funds; a transition between steady states. Nothing here shows that the
arrangement works as a real institution.
