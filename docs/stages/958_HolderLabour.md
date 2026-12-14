# Stage 958: HolderLabour (the capital holder works less)

Status: PROVED

File: [`formal/HolderLabour.lean`](../../formal/HolderLabour.lean) (3 audited declarations; imports Mathlib, `LabourIncomeEffect`, `DepreciationGolden`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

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
