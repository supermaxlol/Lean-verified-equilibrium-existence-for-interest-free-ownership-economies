# Stage 696 — NonLogLoop

Status: PROVED ON PAPER (reduced form)

File: [`formal/NonLogLoop.lean`](../../formal/NonLogLoop.lean). Axiom audits: 4 qualified `#print axioms` (`NonLogLoop.loop_exists`, `NonLogLoop.loop_unique`, `NonLogLoop.loop_exists_witness`, `NonLogLoop.loop_exists_hW_drop_NEGATIVE`); `evidence/axioms/NonLogLoop.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Non-log households inside the loop (686 open item), reduced form.

## Results
1. `sr`: saving rate κ/(1+κ) of an EZ household facing certainty-equivalent factor m; `sr_bounds`, `sr_eq`.
2. `loop_exists`: a consistent aggregate saving level exists (intermediate value theorem on the aggregate saving map).
3. `sr_mono` (0<ρ<1) and `sr_anti` (ρ<0): direction of the saving response.
4. `loop_unique`: unique when 0<ρ<1 and m is antitone in aggregate saving.

## Not claimed / OPEN
- Uniqueness for ρ < 0 — OPEN.
- Wiring the reduced form into the 680 loop in Lean — not done.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 706, 718: uniqueness for EIS below one; wiring.
- Nothing in this note stays OPEN.

Limits (actual): `loop_exists` assumes `hγ : ∀ h, 0 < γ h`, `hW : ∀ h, 0 ≤ W h`, continuity `hm` of the reduced-form return `m` on `Icc 0 (∑ h, W h)` and positivity `hpos` there; `loop_unique` additionally assumes `0 < ρ < 1` and `hanti` (the return does not rise with aggregate saving). The return map `m` is supplied, not derived from the loop's prices, and uniqueness for `ρ < 0` and wiring into the full loop stay OPEN as above. The file header label is PROVED ON PAPER (reduced form); this note previously said PARTIAL and is aligned to the header, with the OPEN items above kept explicit — it is not an unconditional PROVED.

## Witness and NEGATIVE

`loop_exists_witness`: one household, `ρ = 1 / 2`, `γ = W = m = 1`; `loop_exists` and `loop_unique` applied by name. `loop_exists_hW_drop_NEGATIVE`: same `ρ`, `γ`, `m` with `W = -1`; `hγ`, `hm`, `hpos` retained, `hW` dropped, and `Icc 0 (∑ h, W h) = Icc 0 (-1)` is empty, so no fixed point in it exists.
