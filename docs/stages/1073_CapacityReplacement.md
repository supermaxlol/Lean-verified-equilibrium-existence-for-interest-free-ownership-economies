# Stage 1073: CapacityReplacement (capacity, replacement and obsolescence)

File: [`formal/CapacityReplacement.lean`](../../formal/CapacityReplacement.lean) (9 audited declarations; imports Mathlib, `ObsolescenceGap`, `ObsolescenceReserve`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

**Results.**

* `replacement_holds`: investing `δ K0` each period keeps capacity at `K0`.
* `gap_closed`, `converges`: the gap to `I / δ` shrinks by `1 - δ` each period, so capacity converges for `0 < δ ≤ 1`.
* `no_replacement_decays` (NEGATIVE): without investment, positive capacity falls every period.

* `replacement_no_gap_composition`: `replacement_holds` composed with Stage 811's `no_gap_811`, applied in the proof (not merely cited); witness at `δ = β = 1 / 2`, `K0 = V0 = 10`; NEGATIVE drops `β ≤ 1` (`β = 2`) and the scaled value exceeds the value. PARTIAL integration: the other Stage 811 and 812 aliases remain not used in proofs.

**Built on.** Stage 811 (`no_gap_811`, `gap_opens_811`, `gap_never_811`), Stage 812 (`own_floor_812`, `own_sharp_812`, `debt_spiral_812`).

Status: the formal header states no PROVED/PARTIAL label (one capital
good, a constant wear rate and investment taken as given not claimed; the
composition is labelled PARTIAL integration in-file). Label mismatch
flagged: this note previously said **PROVED**, which has no counterpart in
the formal header; no label is upgraded or asserted beyond the header.
Witness and NEGATIVE were already in-file (`witness_replacement_holds`,
applying `replacement_holds` by name at `δ = 1 / 2`, `K0 = 10`, date `3`,
and `replacement_holds_NEGATIVE`, dropping the named replacement condition
`I = δ * K0` with no investment; also the
`replacement_no_gap_composition` witness/NEGATIVE pair, the NEGATIVE
dropping `hβ1`), so this round changed only this note (label alignment;
count corrected 7 to 9).

## Not claimed

Several capital goods, a varying wear rate, or chosen investment.
