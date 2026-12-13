# Stage 1086: Inheritance (inheritance and intergenerational distribution)

File: [`formal/Inheritance.lean`](../../formal/Inheritance.lean) (6 audited declarations; imports Mathlib, `ControlInheritance`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `division_closed`, `division_vanishes`: equal division among at least two heirs sends a line's share to zero.
* `levy_closed`, `levy_converges`, `levy_total`: an estate levy shared equally moves every share to `1 / N` geometrically and keeps the total.
* `no_levy_persists` (NEGATIVE): without a levy, shares never move.

**Built on.** Stage 359 (`estate_split_359`, `dynasty_359`).

Status: **PROVED**.

## Not claimed

A voted levy, or its effect on saving.
