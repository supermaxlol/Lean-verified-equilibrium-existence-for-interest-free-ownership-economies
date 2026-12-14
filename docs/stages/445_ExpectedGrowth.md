# Stage 445: a probability law on shocks, and expectations

Status: PROVED

File: [`formal/ExpectedGrowth.lean`](../../formal/ExpectedGrowth.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits).

## Setup
Shocks are independent across dates, with law `π` on a finite set of states. A path up to horizon `T` has probability `Π_t π(p_t)`.

## Results
- `prob_total`: path probabilities sum to 1.
- `units_formula`: on every path, units at `T` equal `Π_{t<T}(1 + rate_t) · N_0`.
- `expected_units`: expected units at `T` equal `(1 + r̄)^T · N_0`, where `r̄` is the mean reinvestment rate. Independence turns the expected product into a product of expectations.
- `expected_share_bound`: without secondary trade, the expected distance of a share from `1/n` is at most `ρ^T` times its initial distance. For `lam < 1` this falls geometrically.
- `two_state_expected`: with two equally likely states and rates 1 and 1/2, expected units grow by a factor of 7/4 per date.

## Not proved
- Shocks correlated over time.
- Expected household welfare.
