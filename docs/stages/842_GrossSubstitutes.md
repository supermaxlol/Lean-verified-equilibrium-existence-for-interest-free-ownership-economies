# Stage 842 — GrossSubstitutes (uniqueness and convergence of equilibrium prices)

Status: PARTIAL

File: [`formal/GrossSubstitutes.lean`](../../formal/GrossSubstitutes.lean) (6 audited declarations). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, standard axioms only, no sorryAx)

## Why this stage

Stages 233 and 353 show that equilibrium need be neither unique nor stable in general. This stage proves both under
stated conditions on excess demand `z`.

## Proved

- **`unique_of_grossSub`**: with strict gross substitutes and homogeneity of degree zero, any two strictly positive
  equilibrium price vectors are proportional. The normalised equilibrium is unique.
- **`dist_le`, `convergence`, `bounded`, `limit_equilibrium`**: these concern the discrete price adjustment
  `p(t+1) = p t + h z(p t)`. Assume Walras' law, and `p*·z(p t) ≥ m Σ z(p t)²` with `0 < h ≤ m`. Then the distance
  to `p*` never rises and `Σ z(p t)² → 0`. The path is bounded, and every limit point is an equilibrium when `z` is
  continuous.

## Supplied, not claimed

- The conditions on `z` are supplied; they are not derived from preferences.
- It is not shown that the path converges to a single point.
