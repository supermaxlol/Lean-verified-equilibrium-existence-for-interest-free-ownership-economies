# Stage 812 — ObsolescenceReserve (the retention rule that keeps capacity against obsolescence; the debt spiral)

Status: PROVED

File: [`formal/ObsolescenceReserve.lean`](../../formal/ObsolescenceReserve.lean) (11 theorems; imports Mathlib only). Status: **compiled** for the pre-backfill release version only (fresh build of the release in CI: 0 errors, 0 warnings, 9 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx); the backfill declarations below were not compiled in this round and their axiom-audit output is not in evidence.

## Setting

A productive asset of value `K t` yields cash `y K t` per period, with `y > 0`. Each period it loses a share
`δ t ∈ [0, δ̄]` of its value to obsolescence and wear. The path `δ` is arbitrary, subject only to the bound `δ̄ < 1`.

- **Ownership fund.** The fund retains a share `r ∈ [0, 1]` of cash flow for replacement and pays out the rest, so
  `K (t+1) = (1 − δ t + r y) K t`.
- **Debt.** The enterprise owes a fixed service `D > 0` each period and reinvests what is left, so
  `K (t+1) = (1 − δ t) K t + (y K t − D)`. If the remainder is negative, it is met by selling capacity.

## Proved

- **(i) `own_mono`, `own_floor`.** If `r y ≥ δ̄`, capacity never falls, along every depreciation path bounded by `δ̄`.
- **(ii) `own_sharp`.** If `r y < δ̄` and depreciation stays at `δ̄`, capacity falls strictly every period. So
  `r* = δ̄ / y` is the least retention that protects capacity (`rstar_protects`).
- **(iii) `rstar_feasible`, `payout_at_rstar`.** `r* ≤ 1` exactly when `δ̄ ≤ y`. In that case the sustainable payout is
  `(y − δ̄) K`.
- **(iv) `jump_covered`.** A liquid buffer of a share `b ≥ j` of capacity covers a sudden one-off loss of a share `j`.
- **(v) `debt_spiral`, `debt_exhausts`.** Under debt, suppose the net yield cannot cover the service at the start,
  `(y − δ̄) K 0 < D`, with `δ̄ ≤ y`. Then at depreciation `δ̄` capacity falls every period by at least the initial gap,
  and runs out (`K t < 0`) at a finite date. The ownership fund with `r ≥ r*` never reaches that point, because its
  payout is a share of cash flow rather than a fixed amount.

## Not claimed

- Yield per unit of value is taken as constant. If compute prices fall, `y` falls and `r*` rises with it.
- Obsolescence is given as a bound, not as a distribution.

## Backfill

`obsolescence_reserve_witness` applies `own_floor` by name at `y = 1`, `r = 1 / 2`, `δb = 1 / 2`, `K0 = 10`, `t = 2`, and `debt_exhausts` by name in the same parameters with debt service `D = 6`. `own_floor_without_retention_cover_NEGATIVE` drops the named hypothesis `hr : δb ≤ r * y` of `own_floor` in the same model (`y = 1`, `r = 0`, `δb = 1 / 2`, `K0 = 10`, `t = 1`). Qualified `#print axioms` lines for both are in the source; they were not compiled in this round and audit output is not in evidence. Label check: the formal header carries no explicit PROVED/PARTIAL label, so the note's Status: PROVED has no header label to align to — mismatch flagged, label retained for the proved headlines.
