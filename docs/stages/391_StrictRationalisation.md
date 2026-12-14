# Stage 391: strictly concave, strictly monotone rationalisation from Afriat potentials

Status: PARTIAL

Lean 4.35 + Mathlib. 16 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/StrictRationalisation.lean`](../../formal/StrictRationalisation.lean).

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
