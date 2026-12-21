# Stage 500: HonestPool

Status: PROVED

File: [`formal/HonestPool.lean`](../../formal/HonestPool.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 7 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Hidden income limits the pooling rate that can be voted.

Stage 494 assumed incomes are observed. Here a member with true income `y` may report `y - d`, where
`0 ≤ d`. Reporting less lowers its contribution by `τ d` and its equal share by `τ d / N`, so hiding
keeps `g d` with `g = τ (1 - 1/N)`. With probability `a` the report is audited and the member pays the
fine `F d` on the amount hidden. Others' reports are fixed; `x > 0` is the member's income
after the pool under an honest report.

(i) `honest_optimal_iff`: for `0 < a < 1`, truthful reporting maximises expected log utility over all
    amounts the member can hide and still pay the fine exactly when `g ≤ a F`.
(ii) `cap`: equivalently `τ ≤ a F N / (N - 1)`.
(iii) `honest_vote`: among the incentive-compatible rates an undefeated pooling rate exists.
(iv) `no_audit_no_pool`: without audits no positive rate is truthful.

Audit probability and fine are given and audits are accurate: the truth of a report is established
by evidence outside the model. Audit costs and collusion are not included.
## Witness/NEGATIVE backfill
- `cap_witness`: `N = 2`, `a = 1/2`, `F = 2`, `τ = 1/2`; `hN` checked, `cap` applied, and the incentive constraint itself holds (`gain (1/2) 2 = 1/4 ≤ 1 = a * F`).
- `cap_NEGATIVE`: same `a = 1/2` with `F = 0`, `τ = 1` and named hypothesis `hN` (`1 < N`) dropped at `N = 1`; then `gain 1 1 = 0 ≤ a * F` but the cap formula gives `0`, so the equivalence fails.
- Composition: `cap` is the rate form of `honest_optimal_iff` (`g ≤ a * F`); `honest_vote` then selects an undefeated rate among those satisfying it. Audit accuracy/cost and collusion remain outside the model as above.
