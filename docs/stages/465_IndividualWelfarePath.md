# Stage 465: individual households' surplus paths under mixed payout rules

Status: PROVED

File: [`formal/IndividualWelfarePath.lean`](../../formal/IndividualWelfarePath.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 9 clean audits, no sorryAx).

## Setup
This uses the dynamic of stage 463. Household `i` keeps `k_i = lam + (1−lam)x_i` of what its contribution produces. Its own contribution surplus is `θc_i − κc_i²/2`.

## Results
- `isurplus_eq`: household surplus is `(θ²/κ)·f(k_i)` with `f(k) = k − k²/2`.
- `kval_iter`: `k_i(t) = m + (1−lam)(x_i(0) − 1/n)·P_t`, where `m = lam + (1−lam)/n` and `P_t` is stage 463's product.
- `P_bounds`: `0 ≤ P_t ≤ 1`. `P_succ_le`: `P_t` never increases.
- `below_rises`: for `lam ∈ [0, 1]`, a household starting at or below the equal share `1/n` sees its own surplus never fall from one date to the next.
- `above_falls`: for `lam ∈ [0, 1]`, a household starting at or above the equal share sees its own surplus never rise from one date to the next.
- `individual_limit`: for `lam ∈ (0, 1]`, every household's surplus converges to the equal-holdings level `(θ²/κ)·f(m)`.

## Reading
Total surplus rises over time (stage 464), but the move toward equal holdings is not a Pareto improvement: households that start above the equal share lose contribution surplus every date. The proof identifies who gains and who loses. Whether that trade is acceptable is a normative question that the mathematics does not settle.

## Open
- Risk aversion.
- Non-quadratic costs.
- Paths for payouts received, as opposed to contribution surplus.

Four tests: `individual_limit_witness` applies `individual_limit` and `above_falls` at `θ=κ=1`, `lam=1/2`, holdings `(3,1)`: the above-average household's surplus falls toward `15/32`. `individual_limit_NEGATIVE` keeps `θ, κ` and the holdings and drops the named hypothesis `hl0` (`0 < lam`) at `lam=0`: its surplus stays at `15/32`, not the equal-holdings `3/8`. Composition: the share-gap product is stage 463's and total surplus is stage 464's. Hollow: the two levels `15/32` and `3/8` are computed and distinct.
