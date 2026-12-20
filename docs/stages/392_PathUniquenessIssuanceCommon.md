# Stage 392: path uniqueness with issuance, common patience, every γ > 1

Status: PARTIAL

Lean 4.35 + Mathlib. 9 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/PathUniquenessIssuanceCommon.lean`](../../formal/PathUniquenessIssuanceCommon.lean).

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

Four tests (fix brief section 1). Witness:
`witness_unique_issuance_common` checks every hypothesis at horizon
`N = 1` for issuance `g = 1`, `σ = 2`, `c = 6 / 7`, `γ = 5 / 4`,
common patience `![1, 1]` with `β = 1`, starting distribution
`![3 / 64, 3 / 64]`, verifies the explicit equilibrium with return
`32` and saving rates `![1 / 3, 1 / 3]`, and applies
`unique_issuance_common` against an arbitrary second equilibrium with
positive returns. NEGATIVE: `unique_issuance_common_NEGATIVE` drops
the named hypothesis `hbβ : ∀ h, b h = β` with heterogeneous patience
`![1, 2]` and signed starting holdings `![69 / 4, -183 / 16]`; returns
`1` and `32` are then both equilibria with the same date-`1`
distribution, so uniqueness fails. The witness is at horizon one; it
does not by itself exhibit the every-horizon content. Composition:
the file imports stage 389 and the headline composes its reduction
(`eq_to_fix`, `from_rho`); the witness equilibrium itself is restated
here, not imported from stage 373. Hollow: the second equilibrium is
arbitrary and its equality with the explicit one is derived.
