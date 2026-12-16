# Stage 392: path uniqueness with issuance, common patience, every γ > 1

Status: PARTIAL

Lean 4.35 + Mathlib. 7 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/PathUniquenessIssuanceCommon.lean`](../../formal/PathUniquenessIssuanceCommon.lean).

## What is proved

`unique_issuance_common`: in the stage 364 model with **any** issuance `g, σ, c`, every `γ > 1`,
any number of households sharing one patience, any two equilibria with positive returns coincide
at every horizon.

## How

`sum_T`: aggregate wealth after a transition is a data constant, so aggregate savings is
`s_t·X_t` with `X_t` fixed; `ρ_t = (C_t·S(t))^κ`, and `C_t` cancels in the ratio of two solutions.

## Limits (stated honestly)

Common patience only. Issuance with heterogeneous patience is open for every `γ > 1`: the issuance
term is additive and the stage 389 ratio bound fails numerically (by about 5–11%). Numerical
searches found no second equilibrium; that is evidence, not proof. Uniqueness only.
