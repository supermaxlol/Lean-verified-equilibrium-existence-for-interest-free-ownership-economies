# Stage 534: ForeseenMedian

Status: PARTIAL

Scope check: the Lean header now says PARTIAL (21 Dec relabel): the key monotone favourites condition is supplied and known to fail in the model. The claims below are limited to what the Lean states.


File: [`formal/ForeseenMedian.lean`](../../formal/ForeseenMedian.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Label: **PARTIAL**, under the assumptions below.

A foreseen majority rate.

Stage 525 finds a foreseen rate (the rate everyone anticipates is the rate the vote picks) when the vote map is
continuous or increasing. Stage 533 gives a majority winner on a grid. Here voters' values depend on the anticipated
rate `r`, and we ask for `r` equal to the winner.

(i) `fav_mono`: if a voter's value has strictly increasing differences in (anticipated rate, chosen design), every
    favourite rises weakly with the anticipated rate. This is the condition in a checkable form.
(ii) `foreseen_median`: if every favourite rises weakly with `r`, some `r` equals the lower median grid rate, and that
     median is a weighted median of favourites at `r`.
(iii) `foreseen_undefeated`: with concave values as well, that foreseen rate is beaten by no grid rate.

Status: PARTIAL. (i)-(iii) are PROVED, but (ii) and (iii) are conditional on the increasing-favourites
condition, a named hypothesis. That condition can FAIL for stage 524's values: stage 542 (`ForeseenCounter`)
gives a two-household counterexample with common beliefs and log utility; stage 550 (`ForeseenFixed`) uses
continuity of favourites instead. A foreseen rate without the condition is OPEN here.

Four tests: `foreseen_median_witness` constructs three grid designs at rates `0, 1/2, 1` and two weight-`1` voters with constant favourites `0` and `1`, then applies `foreseen_median`. `foreseen_median_NEGATIVE` drops the named hypothesis `hgI` (grid rates in `[0,1]`) by shifting the grid to `2, 5/2, 3`: no anticipated rate in `[0,1]` equals the median grid rate. Composition: passes — `foreseen_median` uses stage 525's `ForeseenRate.fixed_of_monotone` with stage 526's `DesignRule.low_mono` and `DesignRule.low_median`. Hollow: the foreseen rate is derived as a fixed point, not supplied.
