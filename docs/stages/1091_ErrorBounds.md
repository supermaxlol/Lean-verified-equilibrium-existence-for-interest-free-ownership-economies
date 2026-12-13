# Stage 1091: ErrorBounds (error bounds for numerical fixed points)

File: [`formal/ErrorBounds.lean`](../../formal/ErrorBounds.lean) (3 audited declarations; imports Mathlib, `ContribContraction`, `WealthSavingContraction`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `a_posteriori`: for a `K`-contraction with fixed point `xs`, `dist x xs ≤ dist x (T x) / (1 - K)`.
* `a_priori`: the `n`-th iterate is within `K ^ n / (1 - K)` times the first step of the fixed point.
* `steps_suffice`: enough iterations reach any positive tolerance.

**Built on.** Stage 608 (`contract_608`).

Status: **PROVED**.

## Not claimed

Floating-point rounding. The bounds are over the reals.
