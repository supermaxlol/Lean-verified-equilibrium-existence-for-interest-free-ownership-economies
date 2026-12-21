# Stage 389: path uniqueness at every horizon without issuance (one patience level, or γ < 2)

Status: PARTIAL

Scope check: Title says gamma < 2, but Lean covers only 1 < gamma < 2. The claims below are limited to what the Lean states.


Lean 4.35 + Mathlib. 11 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/PathUniquenessNoIssuance.lean`](../../formal/PathUniquenessNoIssuance.lean).

## What is proved

* `eq_to_fix`: with no issuance (`g = 0`) every equilibrium of the stage 364 model with positive
  returns satisfies `ρ_t = G_t(ρ)^((γ−1)/γ)`, `ρ_t` the product of transformed returns.
* `unique_noissuance`: `g = 0`, `1 < γ < 2`, any households: any two equilibria with positive
  returns coincide at **every horizon**.
* `unique_noissuance_common`: the same for **every γ > 1** when all households share one patience.

## How

Extreme ratios `M, m` of two solutions over dates; the fixed-point equation forces `M = m = 1`.

## Limits (stated honestly)

`g = 0` only (issuance: stage 392). Heterogeneous patience with `γ ≥ 2`: stages 393–394, in a region.
Uniqueness only; existence is stage 364. Positive returns are assumed of both equilibria.

Four tests (fix brief section 1). Witness: `witness_unique_noissuance`
checks every hypothesis at horizon `N = 1` for `σ = 2`, `c = 6 / 7`,
`γ = 5 / 4`, patience `![1, 2]`, starting distribution
`![3 / 64, 1 / 32]`, verifies the explicit equilibrium with return
`32` and saving rates `![1 / 3, 1 / 2]`, and applies
`unique_noissuance` against an arbitrary second equilibrium with
positive returns. NEGATIVE: `unique_noissuance_NEGATIVE` drops the
named hypothesis `hx0 : ∀ h, 0 ≤ x0 h` with signed starting holdings
`![69 / 4, -183 / 16]`; returns `1` and `32` are then both equilibria,
so uniqueness fails. The witness is at horizon one; it does not by
itself exhibit the every-horizon content. Composition: OPEN across
stages — the file is Mathlib-only and restates the stage 364
definitions rather than importing them. Hollow: the second
equilibrium is arbitrary and its equality with the explicit one is
derived, not supplied.
