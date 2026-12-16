# Stage 969: ManySaverUnique (many savers: the stationary split is unique)

Status: PROVED

File: [`formal/ManySaverUnique.lean`](../../formal/ManySaverUnique.lean) (3 audited declarations; imports Mathlib, `ManySaverReduce`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Setting of Stage 967.

* `F_anti`: where every `den_i(M)` is positive, `F` strictly falls as the saving mass rises.
* `F_one`: at a stationary split `s` with mass `M = ∑ κ_j s_j`, `F(M) = 1`.
* `unique`: two stationary splits on the simplex are equal.

With Stage 968 this gives exactly one stationary ownership split for any number of savers with
any positive saving fractions.

## Not claimed

That paths converge to it from every start (proved only for two savers, Stage 964).
