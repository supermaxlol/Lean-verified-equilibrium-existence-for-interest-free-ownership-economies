# Stage 414: joint equilibrium of several issues

Status: PARTIAL

File: [`formal/MultiIssueEquilibrium.lean`](../../formal/MultiIssueEquilibrium.lean). Status: **compiled** (full compile: 0 errors, 0 warnings, 6 declarations with qualified `#print axioms` lines (4 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)).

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

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_log_exists` applies `log_exists` to two issues (`θ = 1`, `K = 10`, `A = 1`) and identifies `q = 1` on both issues via `example_two_issues`.
* NEGATIVE: `log_exists_NEGATIVE` drops `hA : ∀ j, 0 < A j` in the same model with `A = -1`: log demand is negative at any positive price while supply is positive, so clearing and hence `MultiJoint` are impossible.
* Composition: The headline composes the box fixed-point result `zero_exists` with stage-408 supply; the witness instantiates the log-demand corollary. Demand is still the supplied log form, hence PARTIAL.
* Hollow test: Equilibrium prices are derived; demand form and technology are supplied. Label unchanged: PARTIAL.
