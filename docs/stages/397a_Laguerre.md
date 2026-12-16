# Stage 397a: Laguerre's rule of signs for real exponential sums

Status: PROVED

Lean 4.35 + Mathlib. 4 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/Laguerre.lean`](../../formal/Laguerre.lean).

## What is proved

* `laguerre`: for `f(τ) = Σ_j β_j e^{λ_j τ}` with increasing exponents `λ_j`, if `f` alternates
  in sign `n` times along increasing points, then the coefficient sequence `β` alternates at
  least `n` times. (Laguerre, 1883: an exponential sum has no more sign changes than its coefficients.)
* `eventually_sign`: for large `τ`, `f` has the sign of its last nonzero coefficient.
* `alt_deriv`: Rolle / mean value step, one alternation is lost under differentiation.
* `lift`: an alternation of the new coefficients `β_j (l_j − c)` lifts back to `β` with one more
  alternation. Proof of `laguerre`: induction, multiplying by `exp(−cτ)` with `c` between the first
  two sign blocks of `β`.

## Limits

A classical analytic lemma, formalised here because Mathlib does not contain it. Used by stage 397.
