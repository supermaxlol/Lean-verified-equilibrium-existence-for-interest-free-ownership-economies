# Stage 923: DepreciationWage (wages, holdings and resources with depreciation)

Status: PROVED

File: [`formal/DepreciationWage.lean`](../../formal/DepreciationWage.lean) (4 audited declarations; imports Mathlib, `WageGrant`, `DepreciationGolden`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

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

## Backfill witness and NEGATIVE

- `stationary_d_witness` applies `stationary_d` by name at `I = Fin 2`, `α = 1 / 2`, `A = 1`, `δ = 0`, `β = fun _ => 1 / 2`, `i0 = 0`.
- `stationary_d_NEGATIVE` drops the single named hypothesis `htop` in the same model with `β = fun i => if i = 0 then 1 / 2 else 1`; household `1` (with `R = 2`) saving `y / 4` at date `0` consumes `3 * y / 4` then `3 * y / 2` and beats living on its wage share `y` at horizon `T = 1`, so the second conjunct of `stationary_d` fails for `i = 1`.
- Audited count 2 → 4, with qualified `#print axioms` lines for both new declarations. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
