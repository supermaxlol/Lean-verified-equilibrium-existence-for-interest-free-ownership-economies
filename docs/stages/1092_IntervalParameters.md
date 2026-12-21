# Stage 1092: IntervalParameters (interval parameters)

File: [`formal/IntervalParameters.lean`](../../formal/IntervalParameters.lean) (6 audited declarations; imports Mathlib, `CapacityReplacement`). Not compiled in this backfill round; no CI verdict in evidence.

**Results.**

* `add_mem`, `mul_mem_nonneg`, `mono_mem`: sums, products of non-negative intervals, and monotone maps send interval inputs to the matching interval outputs.
* `steady_capacity_mem`: if investment lies in `[Il, Ih]` and the wear rate in `[δl, δh]` with `δl > 0`, steady capacity `I / δ` lies in `[Il / δh, Ih / δl]`.
* `witness_steady_capacity_mem`: witness applying `steady_capacity_mem` by name with `I = 4 ∈ [2, 6]` and `δ = 2 ∈ [1, 2]`, every hypothesis checked; `steady_capacity_mem_NEGATIVE` drops the single named hypothesis `hδ` (`δ ∈ [δl, δh]`) in the same model with `δ = 8`, where `4 / 8` lies outside `[2 / 2, 6 / 1]`.

**Built on.** Stage 1073 (`converges_1073`).

Status: **PROVED**.

## Not claimed

Tight bounds. The enclosures are sound, not optimal.
