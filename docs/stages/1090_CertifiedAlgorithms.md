# Stage 1090: CertifiedAlgorithms (certified algorithms with error bounds)

File: [`formal/CertifiedAlgorithms.lean`](../../formal/CertifiedAlgorithms.lean) (7 audited declarations; imports Mathlib, `ProductiveNetwork`, `BellmanContraction`). Not compiled in this backfill round; no CI verdict in evidence.

**Results.**

* `lower_certificate`, `upper_certificate`, `certified_bounds`: in a productive network, any vector with `y ≤ A y + d` lies below the true output, and any with `A z + d ≤ z` lies above it. A computed pair of such vectors brackets the answer.
* `iterate_lower`: every Leontief iterate from zero, with non-negative final demand, is a valid lower certificate.
* `bisection_width`: after `n` halvings an interval of width `w` has width `w / 2 ^ n`.
* `witness_certified_bounds`: witness applying `certified_bounds` by name in the one-good model with input coefficient `1 / 2`, final demand `1`, true output `2`, lower certificate `1`, upper certificate `3`, with every hypothesis (including productivity) checked; `certified_bounds_NEGATIVE` drops the single named hypothesis `hP` (`Productive A`) in the same one-good model with coefficient `1` and demand `0`, where `1` passes both certificate checks against output `0` yet does not bracket it.

**Built on.** Stage 1070 (network output), Stage 258 (`blackwell_258`, `mdp_bellman_258`).

Status: **PROVED**.

## Not claimed

That any particular program computes these vectors. The certificates are checked properties, not code.
