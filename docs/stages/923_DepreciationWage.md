# Stage 923: DepreciationWage (wages, holdings and resources with depreciation)

Status: PROVED

File: [`formal/DepreciationWage.lean`](../../formal/DepreciationWage.lean) (2 audited declarations; imports Mathlib, `WageGrant`, `DepreciationGolden`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 921 closed the no-borrowing stationary state with wage grants and no depreciation. Stage
922 found the capital stock `K*_δ` when a fraction `δ ≥ 0` (economically `δ ≤ 1`) wears out each date. This stage joins
them.

* `resources_d`: with the holder consuming `(R - 1) K` plus its wage share and every other
  household consuming its wage share, total consumption is `A K^α - δ K`. That is output less the
  capital needed to replace wear, so the stock stays at `K`.
* `stationary_d`: at `K*_δ` with `R = 1 - δ + α A K*_δ^(α - 1)` and each grant equal to the wage
  share, the most patient household holding `K*_δ` is optimal for it, every other household's
  best plan is to live on its wage, and capital clears.

So depreciation changes the size of the stock and what is left to consume. It does not change who
holds capital or how the others live.

## Not claimed

Paths away from the stationary state.
