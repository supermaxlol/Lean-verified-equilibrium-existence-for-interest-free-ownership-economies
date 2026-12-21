# Stage 917: ProductionHolder (the no-borrowing stationary state with production)

Status: PROVED

File: [`formal/ProductionHolder.lean`](../../formal/ProductionHolder.lean) (6 audited declarations; imports Mathlib, `StationaryHolder`, `ModifiedGoldenRule`). This backfill edit was not compiled and no CI verdict for it is in evidence.

* `rstar_patient`, `rstar_pos`, `rstar_others`: at `R* = R(K*)` the most patient household has
  `β R* = 1` and every other has `β R* ≤ 1`.
* `production_stationary`: Stage 908 holds at `(R*, K*)`. Capital clears, the most patient
  household's stationary plan is optimal, and every other household consumes its grant.

## Not claimed

Grants equal to wages from production; ties at top patience; convergence.

## Backfill witness and NEGATIVE

- `production_stationary_witness` applies `production_stationary` by name at two households (`Fin 2`), `α = 1 / 2`, `A = 2`, patience `![1 / 2, 1 / 4]`, grants `fun _ => 1`, `i0 = 0`.
- `production_stationary_NEGATIVE` drops the single named hypothesis `htop` (`∀ i, β i ≤ β i0`) in the same model with patience `![1 / 2, 3 / 4]`; `hα`, `hα1`, `hA`, `hβ`, `hβ1`, `hy` still hold. At `rstar = 2` household `1` saving `1 / 4` at date `0` only consumes `3 / 4` then `3 / 2` and beats consuming its grant, so the conclusion fails.
- No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
