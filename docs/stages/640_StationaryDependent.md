# Stage 640 — StationaryDependent

Status: PROVED

File: [`formal/StationaryDependent.lean`](../../formal/StationaryDependent.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 5 linter warnings, not errors).

**Setting.** Every household contributes ≥ ε; states form a two-sided sequence ω : ℤ → A with ANY dependence. X ω t = Zlim(past ω t), where past ω t lists the states before t (612's backward limit).
**Claims.** (i) `X_step`: X solves the share dynamics for all t ∈ ℤ, above the floor ε/D, as a function of the past. (ii) `forward_close`/`forward_tendsto`: every forward path from shares above the floor satisfies |x_n − X_n| ≤ θ̄ⁿ(1/φ² − 1) on every path (611 `forget`). (iii) `unique`: any two-sided solution above the floor equals X (612 `Z_close`). (iv) `law_shift`: if the law of ω is shift invariant, so is the law of the process X.
**Result.** For stationary dependent returns there is exactly one stationary share process among contributors, and every start converges to it geometrically, path by path. Closes the stationary-law item left open by 611/612/638. Not claimed: a closed form for the law.

**Note:** stage 622 `EnvStationary` already gives the a.s./in-law version via windows; this stage is the pathwise special case with contributions in every period.
