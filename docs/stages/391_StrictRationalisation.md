# Stage 391: strictly concave, strictly monotone rationalisation from Afriat potentials

Status: PARTIAL

Lean 4.35 + Mathlib. 18 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/StrictRationalisation.lean`](../../formal/StrictRationalisation.lean).

## What is proved

* Reduction: `u(y) = min_p [U(p) + λ(p)·p·(y − x(p)) − φ(y − x(p))]` over a compact price space
  attains its minimum, equals `U(p)` at `x(p)` under a margin, and makes `x(p)` the **unique**
  maximiser on its budget (`attain`, `u_at`, `unique_max`); strict concavity and strict
  monotonicity pass from the terms to `u`.
* `exists_phi`, `strict_rationalisation`: from continuous potentials with **strict slack**, a
  strictly convex `φ` is built, giving a strictly concave, strictly monotone rationalising utility.

## Why

Stage 379's utilities are only weakly monotone and quasi-concave: with a fixed endowment every
budget hyperplane passes through it, so its level sets are cones.

## Limits (stated honestly)

Potentials with strict slack are an input. Stage 395 supplies them for bounded Lipschitz excess
demand; for merely continuous excess demand this stays open.

Four tests (fix brief section 1). Witness:
`witness_strict_rationalisation` checks every hypothesis for two
observations with `U = 0`, `lam = 1`, prices `![![1, 2], ![2, 1]]` and
bundles `![![2, 1], ![1, 2]]`, whose slack is `0` on the diagonal and
`1` off it, and applies `strict_rationalisation`. NEGATIVE:
`strict_rationalisation_NEGATIVE` drops the named hypothesis
`hpr0 : ∀ p i, 0 < pr p i` with zero prices and constant bundle
`![1, 2]`; every other hypothesis holds (the strict slack is
vacuous), but the budget constraint is then vacuous, so unique
maximality at `![1, 2]` contradicts strict monotonicity at `![2, 3]`.
Composition: OPEN across stages — the file is Mathlib-only; the
Debreu potentials are constructed in stage 395, not imported here.
Hollow: the curvature function and the utility properties are derived
by the headline, not supplied.
