# Stage 534: ForeseenMedian

Status: PARTIAL

Scope check: Label line says proved, but the key monotone favourites condition is supplied and known to fail in the model. The claims below are limited to what the Lean states.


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

Status: proved under the increasing-favourites condition. That condition can FAIL for stage 524's values: stage 542
(`ForeseenCounter`) gives a two-household counterexample with common beliefs and log utility; stage 550
(`ForeseenFixed`) uses continuity of favourites instead.
