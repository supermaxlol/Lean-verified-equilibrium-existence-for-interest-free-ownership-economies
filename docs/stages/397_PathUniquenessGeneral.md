# Stage 397: path uniqueness for every patience profile, every γ > 1, every horizon

Status: PROVED

Lean 4.35 + Mathlib. 7 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/PathUniquenessGeneral.lean`](../../formal/PathUniquenessGeneral.lean).

## What is proved

`unique_noissuance_general`: no issuance (`g = 0`), **any patience profile** (any number of
distinct values `b_h > 0`), any weights, **every γ > 1**, **every horizon N**: any two
equilibria with positive returns coincide at every date. This subsumes stage 389 (γ < 2),
stage 394 (`tanh(Δ/4)` region) and stage 396 (two values) for `g = 0`.

## How

Sign alternation, no determinants. The backward secant recursion of stage 396 holds with forcing
`u_t = Σ_j β_j B_j^t` over the distinct patience values `B_j`, where `β_j = −Q_j D(B_j)`, `Q_j ≥ 0`,
`D(b) = Σ_k b^k X_k`.
* `transfer`: each sign alternation of `X` forces one of `u`, with the same final sign.
* Laguerre's rule (stage 397a) bounds the alternations of `u` (exponents `log B_j`) and of `D ∘ exp`
  (exponents `k`) by those of their coefficients.
* `eventually_sign` fixes the sign at the far end.
Taking `r` maximal with `Q·D(B)` alternating `r` times, the chain produces `r + 1` alternations
of `β`, a contradiction, unless `X = 0` (`core_general`).

## Limits (stated honestly)

* `g = 0` only. With issuance and different patience, uniqueness remains open (numerical searches
  found no second equilibrium; evidence, not proof).
* Uniqueness of the stage-364 perfect-foresight path only, not of equilibrium in general.
  Existence is stage 364. Positive returns are assumed of both equilibria.
