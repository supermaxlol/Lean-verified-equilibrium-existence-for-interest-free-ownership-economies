# Stage 1073: CapacityReplacement (capacity, replacement and obsolescence)

File: [`formal/CapacityReplacement.lean`](../../formal/CapacityReplacement.lean) (7 audited declarations; imports Mathlib, `ObsolescenceGap`, `ObsolescenceReserve`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `replacement_holds`: investing `δ K0` each period keeps capacity at `K0`.
* `gap_closed`, `converges`: the gap to `I / δ` shrinks by `1 - δ` each period, so capacity converges for `0 < δ ≤ 1`.
* `no_replacement_decays` (NEGATIVE): without investment, positive capacity falls every period.

* `replacement_no_gap_composition`: `replacement_holds` composed with Stage 811's `no_gap_811`, applied in the proof (not merely cited); witness at `δ = β = 1 / 2`, `K0 = V0 = 10`; NEGATIVE drops `β ≤ 1` (`β = 2`) and the scaled value exceeds the value. PARTIAL integration: the other Stage 811 and 812 aliases remain not used in proofs.

**Built on.** Stage 811 (`no_gap_811`, `gap_opens_811`, `gap_never_811`), Stage 812 (`own_floor_812`, `own_sharp_812`, `debt_spiral_812`).

Status: **PROVED**.

## Not claimed

Several capital goods, a varying wear rate, or chosen investment.
