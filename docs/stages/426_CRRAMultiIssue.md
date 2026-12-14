# Stage 426: CRRA households in the multi-issue equilibrium (existence, uniqueness, optimality)

Status: PROVED

File: [`formal/CRRAMultiIssue.lean`](../../formal/CRRAMultiIssue.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits).

## Results
- `crra_optimal`: the CRRA saving formula of stage 425 is the household's optimum among
  interior plans on the budget line.
  - Holds for every γ > 0; log is γ = 1.
  - Proof: tangent-line inequality (stage 382 `concave_le`) plus the first-order condition
    (stage 425 `crra_foc`).
- The three stage-414 conditions hold for CRRA households:
  - `spend_le`: spending on an issue never exceeds wealth;
  - `low_point`: at a small enough price, demand exceeds the firm's unconstrained supply;
  - continuity is proved inside `crra_exists`.
- `crra_exists`: a joint equilibrium of any finite set of issues exists, with any finite
  nonempty set of CRRA households per issue (own wealth, patience and γ).
- `crra_exists_unique`: with stage 425, that equilibrium is unique.

## Not claimed
- Cross-price substitution between issues: budgets are segmented per issue, as in 425.
- Corner plans (zero consumption or zero holding).
- Multi-state payoffs inside 414. Stage 424 covers demand continuity there; stage-414
  existence with state-contingent payoffs is not assembled.
