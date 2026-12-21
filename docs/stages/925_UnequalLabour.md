# Stage 925: UnequalLabour (wages with unequal labour)

Status: PROVED

File: [`formal/UnequalLabour.lean`](../../formal/UnequalLabour.lean) (5 audited declarations; imports Mathlib, `WageGrant`). Status: **compiled** for the original declarations (0 errors, 0 warnings, standard axioms only, no sorryAx); the backfill witness and NEGATIVE below are added but not yet compiled.

Stage 921 split one unit of labour equally. Here household `i` supplies `ℓ_i > 0`, with
`Σ ℓ_i = 1`, and earns `ℓ_i w(K)`.

* `unequal_stationary`: at Stage 917's `(R*, K*)`, with each grant equal to `ℓ_i w(K*)`, the most
  patient household holding `K*` is optimal for it, and every other household's best plan is to
  live on its wage.
* `resources_unequal`: total consumption equals output.
* `holder_gap_wage`: at equal labour, the holder consumes strictly more than any other household,
  by exactly its capital income `(R* - 1) K*`.

So unequal labour changes how wages are split. It does not change who holds capital: that is
still set by patience alone.

Backfill (not yet compiled): `witness_unequal_stationary` applies `unequal_stationary` at `α = 1 / 2`, `A = 1`, patience `![1 / 2, 1 / 4]`, labour `![1 / 3, 2 / 3]`; `resources_unequal_NEGATIVE` drops the named hypothesis `hsum` (`∑ i, ℓ i = 1`) with labour `![1 / 3, 1 / 3]`, where total consumption falls short of output by a third of the wage.

## Not claimed

Labour supply chosen by households, and paths away from the stationary
state.
