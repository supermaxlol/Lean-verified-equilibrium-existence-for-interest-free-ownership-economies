# Stage 770 — CRRAContinuous: CRRA saver with a continuous shock distribution

Status: PROVED

File: [`formal/CRRAContinuous.lean`](../../formal/CRRAContinuous.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 6 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Lean module: `CRRAContinuous` (imports `CRRAValueIteration`). Partly closes the "continuous shock
distributions" item.

## Statement

Shocks follow any probability measure `μ` with `ρ > 0` almost surely. The continuation is
`∫ v(ρ R s W) dμ(ρ)`. With `κ = β R^{1−γ} ∫ ρ^{1−γ} dμ ∈ (0,1)`:

* `obj_hom`: for `v = A W^{1−γ}/(1−γ)` the integral factors and the objective is
  `W^{1−γ}((1−s)^{1−γ} + κ A s^{1−γ})/(1−γ)`.
* `T_hom`: the Bellman operator maps `A` to `(1 + (κA)^{1/γ})^γ`, supremum attained.
* `bellman`: `v* = A* W^{1−γ}/(1−γ)` solves the Bellman equation.
* `iterate_hom`, `value_iteration`: from every homogeneous start the iterates are homogeneous with the
  768 coefficients and converge to `v*`.
* `unique_hom`: `v*` is the only homogeneous fixed point.

## Why no measurable selection is needed

On homogeneous values the expectation is a constant times `(RsW)^{1−γ}`, so the maximisation over `s`
is the same one-dimensional problem as with finitely many shocks, solved in closed form by 768's
`bound` and `attain`.

## Limits

* Value iteration from non-homogeneous starts is not covered (comparing integrals needs integrability
  of the start along shocks).
* The log-reward models of 739/746 with continuous shocks need a measurable selection of maximisers
  and stay OPEN.
* No verification theorem over plans with continuous shocks.

## Status

PROVED. `CRRAContinuous.lean` compiles clean on 2026-12-03: 0 errors, 6 audited declarations, standard axioms only, no `sorryAx`. Fixes that day: explicit `γ` in `coef_pos`, `coef` rewritten by `funext` in `unique_hom`, the `T_hom` bound closed by `trans` + `ring`. Scope unchanged: CRRA, homogeneous starts; the log-reward models with continuous shocks stay OPEN.
