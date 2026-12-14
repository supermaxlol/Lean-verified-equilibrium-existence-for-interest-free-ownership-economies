# Stage 513: HonestClaims

Status: PROVED

File: [`formal/HonestClaims.lean`](../../formal/HonestClaims.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Honest claim filing in the cycle with claims.

In stage 502 the pool pays allowed claims in full or pro rata and returns the rest equally. Here a member may file
`d ≥ 0` above the allowed claim. With probability `a ∈ (0,1)` the filing is audited and the member pays a fine `F d`.

(i) `frac_anti`, `paid_total`: filing more lowers the payment rate and never lowers the total paid.
(ii) `exaggerate_le`: exaggerating by `d` raises resources by at most `d`, for any claims filed by others.
(iii) `truthful`: if `1 ≤ a F`, no exaggeration raises expected log resources.
(iv) `cycle_truthful`: in every state of stage 502's cycle, and in expectation with state-contingent filings,
     truthful filing is optimal for each member, whatever exaggerations the others file.
(v) `filed_truthful`: with truthful filing, payments are those of stage 502.

Limits: the fund is taken as given; income reports are stage 500. `1 ≤ a F` is sufficient, not necessary. Fines
leave the economy. Claims below the allowed amount, collusion and false losses created by damage are not covered.
