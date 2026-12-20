# Stage 1086: Inheritance (inheritance and intergenerational distribution)

File: [`formal/Inheritance.lean`](../../formal/Inheritance.lean) (9 audited declarations; imports Mathlib, `ControlInheritance`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `division_closed`, `division_vanishes`: equal division among at least two heirs sends a line's share to zero.
* `levy_closed`, `levy_converges`, `levy_total`: an estate levy shared equally moves every share to `1 / N` geometrically and keeps the total.
* `no_levy_persists` (NEGATIVE): without a levy, shares never move.

* `levy_estate_composition`: `levy_total` composed with Stage 359's `estate_split_359`, applied in the proof; witness shares `![1/4, 3/4]`, estate `8` split by `![1/2, 1/2]`; NEGATIVE drops weights summing to one (`![1, 1]`) and estate conservation fails. `dynasty_359` remains an alias not used in proofs.

**Built on.** Stage 359 (`estate_split_359`, `dynasty_359`).

Status: **PROVED**.

## Not claimed

A voted levy, or its effect on saving.
