# Stage 1086: Inheritance (inheritance and intergenerational distribution)

File: [`formal/Inheritance.lean`](../../formal/Inheritance.lean) (9 audited declarations; imports Mathlib, `ControlInheritance`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

**Results.**

* `division_closed`, `division_vanishes`: equal division among at least two heirs sends a line's share to zero.
* `levy_closed`, `levy_converges`, `levy_total`: an estate levy shared equally moves every share to `1 / N` geometrically and keeps the total.
* `no_levy_persists` (NEGATIVE): without a levy, shares never move.

* `levy_estate_composition`: `levy_total` composed with Stage 359's `estate_split_359`, applied in the proof; witness shares `![1/4, 3/4]`, estate `8` split by `![1/2, 1/2]`; NEGATIVE drops weights summing to one (`![1, 1]`) and estate conservation fails. `dynasty_359` remains an alias not used in proofs.

**Built on.** Stage 359 (`estate_split_359`, `dynasty_359`).

Status: the formal header states no PROVED/PARTIAL label (that a levy is chosen by voters, or its effect on saving, is not claimed there; `no_levy_persists` is labelled NEGATIVE there). Label mismatch flagged: this note previously said **PROVED**, which has no counterpart in the formal header; no label is upgraded or asserted beyond the header. Witness and NEGATIVE were already in-file (`levy_estate_composition_witness`, applying `levy_estate_composition` by name at shares `![1 / 4, 3 / 4]`, levy rate `1 / 2`, estate weights `![1 / 2, 1 / 2]`, estate `8`, and `levy_estate_composition_NEGATIVE`, dropping the named hypothesis `hw` (estate weights sum to one) at weights `![1, 1]` while `hx` and `hN` still hold), so this round changed only this note (label alignment; count verified 9).

## Not claimed

A voted levy, or its effect on saving.
