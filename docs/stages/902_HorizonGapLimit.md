# Stage 902 — HorizonGapLimit (the horizon gaps vanish)

Status: PARTIAL

File: [`formal/HorizonGapLimit.lean`](../../formal/HorizonGapLimit.lean) (5 audited declarations; imports Mathlib, `HorizonGap`). Status: **not compiled in this backfill evidence; no CI verdict**.

Label check (backfill): the formal header carries no PROVED/PARTIAL/NEGATIVE label, so the note label **PARTIAL** above is retained unchanged and flagged as a header/note mismatch; it is not upgraded.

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

## Backfill witness and NEGATIVE

`horizon_gap_limit_witness` applies `holding_gap_tendsto` and `consumption_gap_tendsto` by name at `β = 1 / 2`, `R = 2`, `P = 1`, `y = 0`, `a₀ = 1`, `t = 0`. `consumption_gap_nonneg_NEGATIVE` drops the single named hypothesis `ha₀` in the same model with `a₀ = -1` at `N = 0`, where the consumption gap is `-1`. No existing statement was changed or weakened. Not compiled in this evidence; no CI verdict.
