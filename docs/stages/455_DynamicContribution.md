# Stage 455: contributions that feed later-period ownership

Status: PROVED

File: [`formal/DynamicContribution.lean`](../../formal/DynamicContribution.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits).

## Setup
- Household `i` starts with `u0_i` units. The total is `N0 > 0`.
- Each period it contributes `c_i > 0` and receives one new unit per unit contributed.
  - For example, `c_i` could be its stage-452 best response `θα/κ_i`, which does not depend on its holdings.
- After `t` periods it holds `u0_i + t c_i` of `N0 + tC` units, where `C = Σ c`.

## Results
- `share_gap` (exact): `share_i(t) − c_i/C = (u0_i C − N0 c_i) / (C (N0 + tC))`. The gap shrinks like `1/t`.
- `share_limit`: `share_i(t) → c_i/C`.
  - In the long run, ownership is set by contribution flows: by contribution costs, and by the payout rule through `α`.
  - Differences in initial endowment wash out.
- `equal_costs_equalize`: with equal contributions, every share tends to `1/n`.
- `rich_stay_ahead`: a household that starts above its long-run share stays above it at every finite date. Convergence is one-sided, so the advantage shrinks but is never reversed.

Together with 452 and 454, this links the payout rule to contributions, and contributions to ownership in later periods.

## Open
- Contributions that respond to current holdings.
- New units priced at a market price that changes over time.

Four tests: `share_limit_witness` applies `share_limit` and `rich_stay_ahead` to initial units `(3,1)` with contributions `(1,1)`: household 0's share tends to `1/2` from above. `share_limit_NEGATIVE` keeps the initial units and drops the named hypothesis `hC` (`0 < ∑ c`) with zero contributions: the share stays at `3/4`, not the formula value `0`. Composition: OPEN for an earlier stage theorem — the module imports stage 452 but the share algebra here is proved from `share_gap`; contributions are the stage-452 best responses only by interpretation. Hollow: the constant share `3/4` is computed against the distinct limit `1/2`.
