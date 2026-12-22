# Stage 754b — ReserveNetMaster: 711's retention rule and net-income rules on the reserve loop

Status: PROVED (aligned to the Lean file header; this note previously said PARTIAL)

File: [`formal/ReserveNetMaster.lean`](../../formal/ReserveNetMaster.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 2 linter warnings, not errors).

## Statement
754's step, with two of 711's features:
- retention `Lam p ξ s > 0` depending on the state, the shock and the realised state (a vote as in 712, or a policy);
- realised net income `Inc p ξ s Wv V h ≥ 0`, any rule of the date's state-wealth profile `Wv` and issue volumes `V`
  (operating cost and outside claims with limited liability, or a control-vote outcome that depends on these).
Savings: `S'_h = Lam·(Inc_h + y_h)`.

Results: `nvstep_exists`, `nvstep_pos`, `nvstep_unique`, `nvpath_exists_unique`: exactly one path for any number of
issues. Uniqueness again comes from 753: wealths and volumes are unique, so every rule of them is.

## Not claimed / OPEN
- Vote rules that weight households by their individual holdings of each issue (705/711's unit-weighted votes) when
  issues are redundant: those holdings are not unique (666), so such a vote need not be well defined. With one issue
  (752) or linearly independent payoff columns, holdings are recovered from state wealth and the rule is covered.
- Retention rules depending on the current date's prices (as in 711).
- How households rank retention rates: 755 and 757.
