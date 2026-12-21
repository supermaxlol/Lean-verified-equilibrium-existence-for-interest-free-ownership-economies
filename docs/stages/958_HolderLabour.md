# Stage 958: HolderLabour (the capital holder works less)

Status: PROVED

File: [`formal/HolderLabour.lean`](../../formal/HolderLabour.lean) (5 audited declarations; imports Mathlib, `LabourIncomeEffect`, `DepreciationGolden`). Not compiled in this backfill round; no CI verdict in evidence.

At the stationary state of Stage 922 the most patient household holds `K = K*_δ` and earns the net
capital income `m = (R - 1) K`, where `R = 1 - δ + α A K^(α-1)`. Let it choose hours as in Stage
953, at a wage rate `w > 0`, with the same taste for leisure `φ > 0` as a wage-only household.

* `holder_income_pos`: the holder's net capital income is positive.
* `holder_works_less`: the holder chooses strictly fewer hours than a wage-only household.
* `holder_idle`: if `w ≤ φ (R - 1) K`, the holder's best choice is not to work at all.

So once labour is chosen, ownership and labour separate: capital holders supply less labour, and
with a low enough wage, none.

## Not claimed

The joint fixed point in which the holder's hours feed back into output, wages and the stationary stock. That is open.

## Backfill audit

Witness: `witness_holder_works_less` applies `holder_works_less` at `α = 1 / 2`, `A = 1`, `β = 1 / 2`, `δ = 0`, `w = 2`, `φ = 1`. NEGATIVE: `holder_works_less_NEGATIVE` drops the named hypothesis `hφ` (`0 < φ`); at `φ = 0` both households choose one hour and the strict inequality fails. Label unchanged: PROVED. The formal header carries no explicit status label, so the note label is flagged as unmatched in the header, not upgraded. Witness and NEGATIVE added in this backfill round; not compiled in this round and no CI verdict in evidence.
