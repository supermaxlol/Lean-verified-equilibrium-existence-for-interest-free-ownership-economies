# Stage 925: UnequalLabour (wages with unequal labour)

Status: PROVED

File: [`formal/UnequalLabour.lean`](../../formal/UnequalLabour.lean) (3 audited declarations; imports Mathlib, `WageGrant`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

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

## Not claimed

Labour supply chosen by households, and paths away from the stationary
state.
