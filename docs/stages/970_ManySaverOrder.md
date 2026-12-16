# Stage 970: ManySaverOrder (many savers: who holds more at the stationary split)

Status: PROVED

File: [`formal/ManySaverOrder.lean`](../../formal/ManySaverOrder.lean) (6 audited declarations; imports Mathlib, `ManySaverReduce`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Setting of Stage 967. Let `s` be a stationary split on the simplex and `M = ∑ κ_j s_j` its
saving mass (the share-weighted average saving fraction).

* `order`: a saver who saves a strictly larger fraction holds a strictly larger share.
* `order_le`, `equal_save`: weak order, and equal saving gives equal shares.
* `floor`: every share is at least `(1-λ)γ / (n(1+γ))`.
* `above_avg`: a saver with `κ_i ≥ M` holds at least `1/n`.
* `below_avg`: a saver with `κ_i ≤ M` holds at most `1/n`.

## Not claimed

A formula for the split in terms of the `κ_i` alone.
