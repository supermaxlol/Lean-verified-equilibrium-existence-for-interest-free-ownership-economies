# Stage 682 — EndogenousMenu

Status: PARTIAL

File: [`formal/EndogenousMenu.lean`](../../formal/EndogenousMenu.lean). Axiom audits: 5 qualified `#print axioms` (`EndogenousMenu.epath_exists_unique`, `EndogenousMenu.exit_writeoff`, `EndogenousMenu.spill_mono`, `EndogenousMenu.epath_exists_unique_witness`, `EndogenousMenu.epath_exists_unique_hd1_drop_NEGATIVE`); `evidence/axioms/EndogenousMenu.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

The open projects are `Av X`, a function of installed capacity. The setup `P X` is a 507 setup on the open projects only, and the period is 680's on that menu.
- Exit: units of closed projects are written off.
- Entry: under the spillover rule `spill`, project `j` opens once `Σ_i w i j X_i ≥ thr j`. The base menu `B0` is always open.

- `epath_exists_unique`: exactly one path.
- `exit_writeoff`: closed projects carry no units forward.
- `spill_base`, `spill_mono`, `spill_entry`: the base menu is always open, the menu grows with capacity, and projects enter at their threshold.

Not claimed: salvage of written-off units (that is 683); price-driven entry.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 683: salvage (683); price-driven entry OPEN.
- Whatever the list does not cover stays OPEN.

Limits (actual): `epath_exists_unique` assumes depreciation `hd1 : ∀ j, d j ≤ 1` and an admissible initial state `hp0` (savings positive, holdings nonnegative); the menu rule `Av`, the setup family `P X` on the open projects and the state sequence `ω` are supplied, so entry is capacity-driven only through the supplied `Av` (the `spill` results are separate: `spill_mono` assumes nonnegative weights `hw` and capacity growth `hX`). `exit_writeoff` assumes a step and a closed project. No salvage of written-off units here (683) and no price-driven entry. The file header label is PARTIAL; this note previously said PROVED and is aligned to the header.

## Witness and NEGATIVE

`epath_exists_unique_witness`: one state/project/household, menu `fun _ => Finset.univ`, constant family `fun _ => menuUnitSetup` (679's unit setup copied to the menu type `↥(Finset.univ : Finset (Fin 1))`), initial savings and holdings `1`, shocks `fun _ => 0`, depreciation `1 / 2`; `epath_exists_unique` applied by name. `epath_exists_unique_hd1_drop_NEGATIVE`: same menu, family, initial state and shocks with depreciation `d = fun _ => 2`; `hp0` retained, `hd1` dropped, and any first step forces next holdings `(1 - 2) * (1 + u 0 ⟨0, _⟩) ≤ -1`, contradicting admissibility.
