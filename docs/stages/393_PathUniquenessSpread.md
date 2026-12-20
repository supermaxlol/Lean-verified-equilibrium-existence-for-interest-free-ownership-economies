# Stage 393: path uniqueness, heterogeneous patience, (γ − 1)·tanh(Δ/2) < 1

Status: PARTIAL

Lean 4.35 + Mathlib. 7 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/PathUniquenessSpread.lean`](../../formal/PathUniquenessSpread.lean).

## What is proved

`unique_noissuance_spread`: `g = 0`, patience in `[bL, bU]`, `0 < bL`, `ε = (bL/bU)^N`. If
`(γ − 1)(1 − ε) < 1 + ε`, i.e. `(γ − 1)·tanh(Δ/2) < 1` with `Δ = N·log(bU/bL)`, the equilibrium
path is unique. Contains both cases of stage 389. Superseded in strength by stage 394, which
imports this file for `klog`.

## How

`two_weight` (a two-weight mean inequality), `klog` (`log((X+ε)/(1+εX)) ≤ ((1−ε)/(1+ε)) log X`,
by a derivative check), and a max/min ratio argument (`unique_fixB`).

## Limits (stated honestly)

`g = 0` only; sufficient condition only; `Nonempty H`, positive returns; uniqueness only.

Four tests (fix brief section 1). Witness:
`witness_unique_noissuance_spread` checks every hypothesis at horizon
`N = 1` for `σ = 2`, `c = 6 / 7`, `γ = 3`, patience `![1, 2]` in
`[1, 2]` (so `ε = 1 / 2` and the spread condition is `1 < 3 / 2`),
starting distribution `![5 / 16, 3 / 16]`, verifies the explicit
equilibrium with return `8` and saving rates `![1 / 5, 1 / 3]`, and
applies `unique_noissuance_spread` against an arbitrary second
equilibrium with positive returns. NEGATIVE:
`unique_noissuance_spread_NEGATIVE` drops the named hypothesis
`hx0 : ∀ h, 0 ≤ x0 h` with signed starting holdings
`![15 / 2, -33 / 8]`; returns `1` and `8` are then both equilibria, so
uniqueness fails. The witness is at horizon one; it does not by itself
exhibit the every-horizon content. Composition: the file imports
stage 389 and the headline composes its reduction (`eq_to_fix`,
`from_rho`); the witness equilibrium itself is restated here. Hollow:
the second equilibrium is arbitrary and its equality with the
explicit one is derived, not supplied.
