# Stage 453: outcome-dependent payoffs inside the multi-issue equilibrium

Status: PROVED

File: [`formal/StateContingentIssues.lean`](../../formal/StateContingentIssues.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 2 clean audits).

## Setup
Stage 414 took household demand for issues as given. Here that demand comes from payoffs that depend on the outcome.
- Issue `j` pays `x_j > 0` per unit only in outcome state `j`. That outcome has probability `π_j > 0`, and the probabilities sum to 1.
- A household with log utility splits savings `S` into spending `y_j`, buying `y_j/q_j` units of each issue.
- It maximises `Σ π_j log(x_j y_j / q_j)`.

## Results
- `contingent_optimal`: spending `y_j = π_j S` (each outcome's probability share of savings) does at least as well as any other split of `S`, whatever the payoffs `x` and prices `q`. The proof is Jensen's inequality for `log` (Gibbs' inequality).
- `contingent_exists_unique`: the resulting total demand `π_j S / q_j` has the stage-414 log form.
  - So a joint equilibrium of all issues exists, by 414 `log_exists`.
  - It is unique, by 421 `multi_log_unique`.
  - At that equilibrium, prices, capacities and enterprise funding are consistent with households' optimal portfolios across outcomes.
- `payoff_irrelevant`: demand, and so the equilibrium, does not depend on the payoff profile. This holds by definition here: payoffs change households' welfare, not their spending.

## Open
- Issues whose payoffs overlap across states (general incomplete markets).
- Utility other than log, where spending depends on payoffs and prices together.

Four tests: `contingent_optimal_witness` applies `contingent_optimal` at probabilities `(1/2,1/2)`, payoffs and prices `1`, savings `2`, spending `(3/2,1/2)`, and `contingent_exists_unique` for the resulting demand. `contingent_optimal_NEGATIVE` keeps that model and drops the named hypothesis `hyS` (`∑ y = S`): spending `(2,2)` beats the claimed optimum. Composition: existence and uniqueness compose stages 414 and 421 through `contingent_exists_unique`. Hollow: the optimal expected utility is computed as `0` and the negative instance exceeds it by `log 2`.
