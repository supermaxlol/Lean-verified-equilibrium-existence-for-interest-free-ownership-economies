# Stage 683 — FailureLoop

Status: PARTIAL

File: [`formal/FailureLoop.lean`](../../formal/FailureLoop.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 3 linter warnings, not errors).

Failure `F s j` is part of the realised state. Failed projects have depreciation 1 (`Dd`): all their units are wound down after paying the period's payoff. With 649's technology that payoff is the wind-down value (`Rf_fail`).

- `fpath_exists_unique`: exactly one path.
- `failed_removed`, `failed_capacity_zero`: no units or capacity remain after a failure.
- `rebuild`: capacity after a failure comes only from new financing.
- Failure pricing: 602 applies to each period's equilibrium. It is cited, not re-proved.

Not claimed: joint failure (excluded by `hcov`); failure probability responding to effort.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 698, 703, 748, 749, 751: joint failure (impossible without storage, 698; reserve replaces storage, 748/749/751); effort-dependent failure OPEN.
- Whatever the list does not cover stays OPEN.
