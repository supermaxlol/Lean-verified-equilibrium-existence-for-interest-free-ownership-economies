# Stage 962: TwoSaverUnique (the two-saver split is unique)

Status: PROVED

File: [`formal/TwoSaverUnique.lean`](../../formal/TwoSaverUnique.lean) (2 audited declarations; imports Mathlib, `TwoSaverSplit`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Continuing Stage 961. Write `D(x) = κ₁ x + κ₂ (1 - x)` and `c = (1 - λ) γ / 2`.

* `fixed_poly`: `g(x) = x` gives `h(x) = (1 + γ) x D(x) - (1 + λγ) κ₁ x - c D(x) = 0`.
* `unique`: if `κ₁, κ₂ > 0`, `γ > 0` and `λ < 1`, at most one share in `[0, 1]` is a fixed point.

The reason: `h` is a quadratic with `h(0) = -c κ₂ < 0` and `h(1) = c κ₁ > 0`, so it crosses zero
once on `[0, 1]`. Together with Stage 961, the stationary split of two savers exists and is
unique, and the more frugal saver holds more than half.

## Not claimed

Convergence of the share path to this split from any start. That is open.
