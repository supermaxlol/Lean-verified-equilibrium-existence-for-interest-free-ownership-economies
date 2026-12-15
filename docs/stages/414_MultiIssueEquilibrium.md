# Stage 414 (draft): joint equilibrium of several issues

Status: PARTIAL

File: [`formal/MultiIssueEquilibrium.lean`](../../formal/MultiIssueEquilibrium.lean). Status: **compiled** (full compile: 0 errors, 0 warnings, 4 clean audits).

## Results
- `zero_exists`: a box version of the Poincaré–Miranda theorem, proved from the repo's existing Brouwer fixed-point theorem by a clamped price-adjustment map. Suppose each excess demand is continuous on a box of prices, is non-negative when its own price is at the bottom of the box, and non-positive when it is at the top. Then some price vector clears every market exactly.
- `multi_issue_exists`: several enterprises, each with the convex cost of 408. Household demand may depend on all prices. Assume demand is continuous, never spends more than total wealth, and is large enough at low prices. Then there are prices at which:
  - every capacity is optimal at its own price;
  - every issue clears;
  - every enterprise pays its costs from its own sale proceeds.
- `log_exists`: households that spend fixed shares of wealth on each issue (log utility) meet these assumptions without further conditions.
- Example: two issues with θ = 1, K = 10, and spending 1 on each give price 1 and capacity 1 for both.

## Scope
For CRRA households in incomplete markets, it is still open whether demand is continuous jointly in all prices (see stage 380). So `multi_issue_exists` assumes it outside the log case.

The same-date secondary market is not included, and uniqueness is not claimed.


Update (Stage 1113): CRRA demand is now proved continuous in the state prices. Continuity in the asset prices themselves, which this stage assumes, stays OPEN when markets are incomplete.
