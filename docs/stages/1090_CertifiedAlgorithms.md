# Stage 1090: CertifiedAlgorithms (certified algorithms with error bounds)

File: [`formal/CertifiedAlgorithms.lean`](../../formal/CertifiedAlgorithms.lean) (5 audited declarations; imports Mathlib, `ProductiveNetwork`, `BellmanContraction`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `lower_certificate`, `upper_certificate`, `certified_bounds`: in a productive network, any vector with `y ≤ A y + d` lies below the true output, and any with `A z + d ≤ z` lies above it. A computed pair of such vectors brackets the answer.
* `iterate_lower`: every Leontief iterate from a non-negative start is a valid lower certificate.
* `bisection_width`: after `n` halvings an interval of width `w` has width `w / 2 ^ n`.

**Built on.** Stage 1070 (network output), Stage 258 (`blackwell_258`, `mdp_bellman_258`).

Status: **PROVED**.

## Not claimed

That any particular program computes these vectors. The certificates are checked properties, not code.
