# Stage 525: ForeseenRate

Status: PARTIAL

Scope check: Note labels itself proved for any period model, but the needed continuity or monotonicity is supplied, not derived. The claims below are limited to what the Lean states.


File: [`formal/ForeseenRate.lean`](../../formal/ForeseenRate.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx).

Label: **PARTIAL**, under the assumptions below.

A pooling rate that households foresee, for any period model.

Stage 524 does not let households foresee the pooling rate when they buy. Suppose households anticipate a rate
`r`, buy, produce, file and vote, and the vote returns `V r`. A foreseen rate is a fixed point `V r = r`. Stage 520
proves one exists under common beliefs and log utility. Here, for any beliefs and risk aversions:

(i) `fixed_of_continuous`: if `V` is continuous on `[0,1]` with values in `[0,1]`, a foreseen rate exists.
(ii) `fixed_of_monotone`: if `V` is increasing (a higher anticipated rate never lowers the vote), one exists
     without continuity.
(iii) `no_fixed`: a map that is neither has none, so some condition is needed.
(iv) `least_fixed`: under (ii) there is a least foreseen rate.

Limits: whether the vote of stage 524 is continuous or increasing in the anticipated rate is not proved here; the
vote there is a selection from undefeated choices and may jump. So for stage 524 the result is conditional.

Four tests: `fixed_of_continuous_witness` constructs the vote `V x = (x + 1) / 2`, checks continuity and that it maps `[0,1]` into itself, then applies `fixed_of_continuous`. `fixed_of_continuous_NEGATIVE` drops the named hypothesis `hmap`: the continuous vote `V x = 2` has no foreseen rate in `[0,1]`. Composition: OPEN — this module imports only Mathlib, so no earlier stage theorem is used. Hollow: the conclusion is the existence of a fixed point, not a supplied hypothesis or a definition unfolded.
