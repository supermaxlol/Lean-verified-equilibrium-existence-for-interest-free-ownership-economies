# Stage 450: expected household welfare under uncertainty

Status: PROVED

File: [`formal/ExpectedWelfare.lean`](../../formal/ExpectedWelfare.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 4 clean audits).

## Setup
- Finitely many outcome states, each with a probability `π`.
- In each state a distribution rule pays out the total `T`.
- Welfare of household `i` is `u(b + d)`, where `b` is its prior resources and `d` its payout, with `u` concave.

## Results
- `expected_rule_bound`: expected total welfare under any full-payout rule is at most the expected equal-split bound from 432.
- `expected_equalizing_attains`: a rule that equalizes final resources in every state attains that bound.
- `expected_jensen`: a household's expected welfare is at most the welfare of its expected resources. Removing its risk while keeping the mean (full protection at a fair contribution) weakly raises its expected welfare.
- `risk_cost_example`: in the stage-434 economy under pro rata, with log utility:
  - household 2 gets 9 or 7, and its expected welfare is strictly below `log 8`;
  - household 0 gets 10 in both states and loses nothing to risk.

## Limits
- Which social welfare function to use is a normative choice; the mathematics does not settle it.
- Welfare over many dates with discounting along the stochastic run is open.

Four tests: `expected_jensen_witness` applies `expected_jensen` to two equally likely states with resources 9 and 7 and utility `-(x-8)^2`, where expected welfare is `-1`, strictly below the `0` at the mean resource 8. `expected_jensen_NEGATIVE` keeps the same states and resources and drops the named hypothesis `hu` (concavity): with convex utility `(x-8)^2` the conclusion `1 ≤ 0` fails. Composition: `expected_jensen` itself is Jensen for the concave utility, and the module's rule bound composes stage 432's `rule_bound`. Hollow: the strict gap `-1 < 0` is computed, not a supplied hypothesis or an unfolded definition.
