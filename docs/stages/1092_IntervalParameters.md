# Stage 1092: IntervalParameters (interval parameters)

File: [`formal/IntervalParameters.lean`](../../formal/IntervalParameters.lean) (4 audited declarations; imports Mathlib, `CapacityReplacement`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `add_mem`, `mul_mem_nonneg`, `mono_mem`: sums, products of non-negative intervals, and monotone maps send interval inputs to the matching interval outputs.
* `steady_capacity_mem`: if investment lies in `[Il, Ih]` and the wear rate in `[δl, δh]` with `δl > 0`, steady capacity `I / δ` lies in `[Il / δh, Ih / δl]`.

**Built on.** Stage 1073 (`converges_1073`).

Status: **PROVED**.

## Not claimed

Tight bounds. The enclosures are sound, not optimal.
