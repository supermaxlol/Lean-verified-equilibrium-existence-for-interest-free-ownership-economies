# Stage 811 — ObsolescenceGap (hardware obsolescence against a debt schedule)

Status: PROVED

File: [`formal/ObsolescenceGap.lean`](../../formal/ObsolescenceGap.lean) (7 theorems; imports Mathlib only). Status: **compiled** for the pre-backfill release version only (fresh build of the release in CI: 0 errors, 0 warnings, 5 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx); the Batch H backfill declarations below were not compiled in this round and their axiom-audit output is not in evidence.

## Setting

Hardware worth `V0 > 0` loses value at rate `δ ∈ [0, 1)` per period, from obsolescence plus wear, so `V t = V0 (1 − δ)^t`.
It is financed with debt `D0 ∈ [0, V0]`, repaid on a fixed schedule that removes a share `m ∈ [0, 1)` of the balance each
period: `D t = D0 (1 − m)^t`. A collateral gap is a date with `V t < D t`.

## Proved

- **(i) `gap_never`.** If repayment keeps pace with obsolescence, `δ ≤ m`, there is never a gap.
- **(ii) `gap_opens`.** If obsolescence outpaces repayment, `m < δ`, a gap opens at some date, however small the debt
  `D0 > 0` is.
- **(iii) `gap_persists`.** Once a gap is open, it stays open at every later date.
- **(iv) `own_no_gap`.** An ownership claim on a share `β ∈ [0, 1]` of the hardware is worth `β V t ≤ V t`. It never has
  a gap, at any obsolescence rate.
- **(v) `example_gap`.** Hardware worth 10 is financed with 8, loses 30% of its value a period, and is repaid at 20% a
  period. It is covered at date 1 (7 against 6.4) and short at date 2 (4.9 against 5.12).

## Not claimed

- A gap is not yet a realised loss. The creditor may hold other collateral, guarantees or revenue. Realised shortfall is
  treated in 807.
- Obsolescence is deterministic here. Stage 812 adds a sudden one-off loss.

## Batch H 600 to 899

gap_witness_composition ties the numerical example to gap_opens, gap_persists and gap_never. gap_without_rate_order_NEGATIVE drops the rate order in the same debt model.

Check-first in this round: witness and NEGATIVE already present with qualified `#print axioms` lines, so the formal file was not edited. Those declarations were not compiled in this round and audit output is not in evidence. Label check: the formal header carries no explicit PROVED/PARTIAL label, so the note's Status: PROVED has no header label to align to — mismatch flagged, label retained for the proved headlines.
