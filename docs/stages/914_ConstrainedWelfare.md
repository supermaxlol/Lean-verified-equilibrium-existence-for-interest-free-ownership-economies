# Stage 914: ConstrainedWelfare (welfare in the no-borrowing stationary state)

Status: PROVED

File: [`formal/ConstrainedWelfare.lean`](../../formal/ConstrainedWelfare.lean) (6 audited declarations; imports Mathlib, `StationaryHolder`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

* `htm_value`: a household consuming a constant grant `y` gets `log y / (1 - β)`.
* `holder_value`: the capital holder gets `log ((R - 1) K + y) / (1 - β)`.
* `holder_gap`: with `R > 1`, `K > 0`, the holder's value is strictly higher at the same `β`.
* `grant_floor_value`: the grant gives every household a finite lifetime value.
* `no_grant_htm_zero`: with no grant and no saving, consumption is zero.

## Not claimed

Comparisons across different discount factors; welfare along the transition.
