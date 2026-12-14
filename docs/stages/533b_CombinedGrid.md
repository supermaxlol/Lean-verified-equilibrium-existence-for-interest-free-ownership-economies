# Stage 533b: CombinedGrid

Status: PROVED

File: [`formal/CombinedGrid.lean`](../../formal/CombinedGrid.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx).

Label: **proved**, under the assumptions below.

Stage 533 applied to stage 524's voters.

(i) `vc_grid_condorcet`: with stage 524's expected values `VC` (different beliefs, different CRRA with `δ > -1`,
    positive payoffs), the weighted median of grid favourites is beaten by no grid rate.

Limits: as in 533, only grid rates are compared here; the continuum version is `CombinedCycle.cundef_exists`.
