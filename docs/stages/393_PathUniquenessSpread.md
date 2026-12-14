# Stage 393: path uniqueness, heterogeneous patience, (γ − 1)·tanh(Δ/2) < 1

Status: PARTIAL

Lean 4.35 + Mathlib. 5 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/PathUniquenessSpread.lean`](../../formal/PathUniquenessSpread.lean).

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
