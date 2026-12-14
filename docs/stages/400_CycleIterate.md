# Stage 400: the ownership cycle at every date

Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 3 clean audits `[propext, Classical.choice, Quot.sound]`). Source: [`formal/CycleIterate.lean`](../../formal/CycleIterate.lean).

## What is proved
`perpetual_cycle`: assume positive income at every date and a nonnegative per-unit net distribution. Then there is an equilibrium path with an ownership-market equilibrium at every date `t`, holdings carried forward as the next date's ownership, next resources equal to `income + Σ holdings · net`, supply conserved and resources positive. `formation_then_perpetual_cycle` starts this path from a voluntary formation.
## Limits
The path is selected by choice, not unique. Prices are not claimed to converge. Resources are not claimed to grow.
