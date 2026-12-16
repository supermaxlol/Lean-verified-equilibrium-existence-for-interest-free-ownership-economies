# Stage 685 — RobustLoop

Status: PARTIAL

File: [`formal/RobustLoop.lean`](../../formal/RobustLoop.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 1 linter warning, not errors).

Stages 680–683 run together. Each date has an aggregate shock `ξ`, known before trading, and the setup is `P X ξ`. Then the state is realised. The menu depends on capacity, claims are adjudicated, and failed projects are wound down.

- `rpath_exists_unique`: exactly one path for every sequence of shocks and states.
- `branch_accounts`: in every branch, resources stay positive, the pools only redistribute, no allowed claim is overpaid, and the claims pool pays out no more than it collected.
- `rfailed_removed`, `rexit`: failed and closed projects carry no units forward.

Not claimed: every project failing in the same state; filing, delay and cost of disputes.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 698, 751: joint failure; filing/delay/dispute costs OPEN.
- Whatever the list does not cover stays OPEN.
