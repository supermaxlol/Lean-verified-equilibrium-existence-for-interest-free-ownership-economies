# Stage 400: the ownership cycle at every date

Status: PARTIAL. Gap: per-date preferences, income and payoffs are supplied.

Lean 4.35 + Mathlib. Status: **partial** (full compile: 0 errors, 0 warnings, 5 declarations with qualified `#print axioms` lines (3 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)). Source: [`formal/CycleIterate.lean`](../../formal/CycleIterate.lean).

## What is proved
`perpetual_cycle`: assume positive income at every date and a nonnegative per-unit net distribution. Then there is an equilibrium path with an ownership-market equilibrium at every date `t`, holdings carried forward as the next date's ownership, next resources equal to `income + Σ holdings · net`, supply conserved and resources positive. `formation_then_perpetual_cycle` starts this path from a voluntary formation.
## Limits
The path is selected by choice, not unique. Prices are not claimed to converge. Resources are not claimed to grow.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_perpetual_cycle` applies `perpetual_cycle` to two households, one issue of supply `2`, unit CRRA data, income `1`, net distribution `1/2`, initial resources `3` and ownership `1` each; every hypothesis is checked numerically.
* NEGATIVE: `perpetual_cycle_NEGATIVE` drops `hnet : ∀ t j, 0 ≤ net t j` in the same model with net distribution `-2`: date-1 resources sum to `-2` at any date-0 equilibrium, so no path satisfies the conclusion for any data.
* Composition: The headline composes the stage-399 handoff market (`OwnershipLimit` via `eqOf`) at every date; the witness is that composition on concrete data, not a Mathlib-only restatement.
* Hollow test: The equilibrium path, prices, consumption and holdings are derived by the headline; only the concrete parameters are supplied. Label: PARTIAL.
