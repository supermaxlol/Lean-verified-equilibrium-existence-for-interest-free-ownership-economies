# Stage 889 — HorizonGap (the finite-horizon gap, exactly, and how fast it closes)

Status: PARTIAL

File: [`formal/HorizonGap.lean`](../../formal/HorizonGap.lean) (10 audited declarations; imports Mathlib, `HorizonConvergence`). This backfill edit was not compiled and no CI verdict for it is in evidence.

Stage 886 proved that the horizon-`N` plans converge to the long-run plans as `N` grows. It
gave no rate. Here we give the gap exactly. Prices are the Stage 878 stationary prices, with
`β R = 1`, `R > 1`.

Write `N = t + d`, so `d` dates remain after date `t`, and `B = β^(t+d+1)`.

* `holding_gap`: `a₀ - aH = a₀ (β^d - B) / (1 - B)`. Holdings fall short of `a₀` by this much.
* `holding_gap_nonneg`, `holding_gap_le`: `0 ≤ a₀ - aH ≤ a₀ β^d / (1 - β)`. The gap shrinks
  geometrically in the number of dates left.
* `aggregate_gap`: the same formula for total holdings against the stock `K = Σ a₀`.
  This is the exact amount by which the horizon plans fail to hold the stock at date `t`.
* `consumption_gap`, `consumption_gap_le`: horizon consumption exceeds the long-run level by
  `(R - 1) a₀ β^(N+1) / ((1 - β^(N+1)) P)`, at most `(R - 1) a₀ β^(N+1) / ((1 - β) P)`.

## Not claimed

A price sequence that clears the stock at every finite horizon, and its limit.

## Witness and NEGATIVE

- `holding_gap_witness` applies `holding_gap` and `holding_gap_le` by name at `β = 1 / 2`, `R = 2`, `a₀ = 1`, `t = 0`, `d = 1`: the exact gap with one date left and its geometric bound.
- `holding_gap_NEGATIVE` drops the single named hypothesis `hβR` (`β * R = 1`): the same model with `R = 3`. The exact gap is then `1 / 4`, not the formula's `1 / 3`.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PARTIAL. The label is not upgraded.
