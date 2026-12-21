# Stage 533: ConcavePeak

Status: PROVED

File: [`formal/ConcavePeak.lean`](../../formal/ConcavePeak.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Concave voter values give a majority winner on a grid of rates.

Stage 524 shows that each voter's expected value of the pooling rate is concave on `[0, 1]` (`VC_concave`), with
different beliefs and different CRRA. Stage 526 shows that single-peaked preferences over ordered designs have a
weighted median that no majority beats. This stage joins them.

(i) `singlePeaked_of_concave`: a concave function, read on any increasing grid inside `[0, 1]`, is single-peaked
    around its grid maximum.
(ii) `grid_favourite`: every voter has a favourite grid point.
(iii) `grid_condorcet`: with concave values, the weighted median of the grid favourites is beaten by no grid rate,
     by any majority of weight.
(iv) `uniform_grid`: the grid `i / n`, `i = 0..n`, satisfies the conditions.

Applied to 524: take `F k := VC (δ k) (π k) (y k) (y' k)` and `VC_concave`; see `CombinedGrid.lean`.

Limits: this stage compares grid rates only. The continuum statement (every rate in `[0, 1]` compared) is not
new: it is stage 494's `PoolVote.condorcet`, applied to 524 as `CombinedCycle.cundef_exists`. What this stage adds is
the link to stage 526's ordered-design rule (`DesignRule.median_undefeated`, `low`).

Four tests: `grid_condorcet_witness` constructs three grid designs at rates `0, 1/2, 1`, two weight-`1` voters with concave quadratic values peaked at `0` and `1`, then applies `grid_condorcet`. `grid_condorcet_NEGATIVE` drops the named hypothesis `hw` (nonnegative weights): with weights `(-1,0)` every grid rate fails against itself (`-1 ≤ -2` is false). Composition: passes — `grid_condorcet` uses stage 526's `DesignRule.median_undefeated` and `DesignRule.low_median`. Hollow: the undefeated median is derived, not supplied.
