# Stage 902 — HorizonGapLimit (the horizon gaps vanish)

Status: PARTIAL

File: [`formal/HorizonGapLimit.lean`](../../formal/HorizonGapLimit.lean) (3 audited declarations; imports Mathlib, `HorizonGap`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 889 bounded how far the finite-horizon plan sits from the infinite-horizon plan. Here we
show both gaps go to zero.

* `holding_gap_tendsto`: at any date `t`, the holdings gap goes to zero as the remaining horizon
  `d` grows. The bound `a₀ β^d / (1 - β)` does not depend on `t`, so the speed is the same at
  every date.
* `consumption_gap_nonneg`: the finite-horizon plan never consumes less than the infinite one.
* `consumption_gap_tendsto`: the consumption gap goes to zero as the horizon `N` grows.

These hold at the stationary prices of Stage 878 only.

## Not claimed

A finite-horizon clearing price sequence.
