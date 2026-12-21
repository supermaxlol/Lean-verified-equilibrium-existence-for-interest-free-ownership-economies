# Stage 1091: ErrorBounds (error bounds for numerical fixed points)

File: [`formal/ErrorBounds.lean`](../../formal/ErrorBounds.lean) (5 audited declarations; imports Mathlib, `ContribContraction`, `WealthSavingContraction`). Not compiled in this backfill round; no CI verdict in evidence.

**Results.**

* `a_posteriori`: for a `K`-contraction with fixed point `xs`, `dist x xs ≤ dist x (T x) / (1 - K)`.
* `a_priori`: the `n`-th iterate is within `K ^ n * dist x xs` of the fixed point.
* `steps_suffice`: enough iterations reach any positive tolerance.
* `witness_a_posteriori`: witness applying `a_posteriori` by name to the halving map `T x = x / 2` on `ℝ` with `K = 1 / 2`, fixed point `0`, starting point `2`, with every hypothesis checked; `a_posteriori_NEGATIVE` drops the single named hypothesis `hxs` (`T xs = xs`) in the same model with `xs = 2`, `x = 0`, where the bound would read `dist 0 2 ≤ 0` and fails.

**Built on.** Stage 608 (`contract_608`).

Status: **PROVED**.

## Not claimed

Floating-point rounding. The bounds are over the reals.
