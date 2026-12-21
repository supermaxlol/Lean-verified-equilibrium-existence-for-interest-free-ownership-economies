# Stage 466: the path of payouts received under mixed payout rules

Status: PROVED

File: [`formal/PayoutPath.lean`](../../formal/PayoutPath.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 7 clean audits, no sorryAx).

## Setup
This uses the dynamic of stage 463. Household `i` receives `lam·θc_i`, the contributor share of its own output, plus `(1−lam)x_i` of the pooled output `θΣc_j`.

## Results
- `payout_total`: payouts sum exactly to total output, so output is fully distributed.
- `payout_eq`: payout is `(θ²/κ)(m + (1−lam)(lam + n·m)(x_i − 1/n))`, where `m = lam + (1−lam)/n`.
- `payout_iter`: along the dynamic, the gap term scales by stage 463's `P_t`.
- `coef_nonneg`: the gap coefficient is nonnegative for `lam ∈ [0, 1]`.
- `payout_below_rises`: for `lam ∈ [0, 1]`, a household starting at or below the equal share `1/n` never receives less than it did at the previous date.
- `payout_above_falls`: for `lam ∈ [0, 1]`, a household starting at or above the equal share never receives more than it did at the previous date.
- `payout_limit`: for `lam ∈ (0, 1]`, every household's payout converges to the equal-holdings payout `(θ²/κ)m`.

## Reading
Payouts follow the same pattern as contribution surplus (stage 465). Below-average holders gain and above-average holders lose until everyone reaches the equal-holdings payout. Whether that redistribution is acceptable is a normative question that the mathematics does not settle.

## Open
- Risk aversion.
- Non-quadratic costs.

Four tests: `payout_limit_witness` applies `payout_limit` and `payout_above_falls` at `θ=κ=1`, `lam=1/2`, holdings `(3,1)`: the above-average household's payout falls toward `3/4`. `payout_limit_NEGATIVE` keeps `θ, κ` and the holdings and drops the named hypothesis `hl0` (`0 < lam`) at `lam=0`: its payout stays at `3/4`, not `m = 1/2`. Composition: payouts are built from stage 463 contributions and stage 465's gap product. Hollow: frozen payout and limit are computed distinct numbers.
