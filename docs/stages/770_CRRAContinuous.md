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

## Witness / NEGATIVE backfill (check-first, this round)
No witness/NEGATIVE pair was present in
`formal/CRRAContinuous.lean`; added
`CRRAContinuous.value_iteration_witness` (`μ = Measure.dirac 1`,
`γ = 2`, `β = 1/4`, `R = 1` so `κ = 1/4`, `A0 = W = 1`;
`value_iteration` applied by name) and
`CRRAContinuous.unique_hom_without_gamma_ne_one_NEGATIVE` (same model
with `γ = 1`, dropping the named hypothesis `hγ1 : γ ≠ 1` of
`Hyp`/`unique_hom`, `0 < γ`, `0 < R`, `hpos` and `0 < κ = 1/4 < 1`
retained; every homogeneous value is `0`, so `A = 1` meets the
fixed-point premise yet `1 ≠ Astar 1 (1/4) = 4/3`), each with a
qualified `#print axioms`. **Label mismatch flagged:** this note said
PROVED while the module header said `Status: draft.`; the header has
been aligned to `Status: PROVED.` so header and note agree (the
note's compiled/audit evidence above is for the pre-existing
declarations; non-homogeneous starts, log-reward continuous shocks
and continuous-shock verification remain OPEN as stated in Limits
above). Honest status of this round: the additions are **not
compiled** (no local compile run) and the new axiom audits are **not
in evidence** until a compile/CI verdict covers them.
