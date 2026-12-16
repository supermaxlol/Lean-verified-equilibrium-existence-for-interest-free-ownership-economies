# Stage 686 — ForwardLoop

Status: PARTIAL

File: [`formal/ForwardLoop.lean`](../../formal/ForwardLoop.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Households have log felicity and plan to horizon `N_h`. By 670/671 the optimal consumption rate is `1/(1+β a n)` for any price path. So the loop is forward-looking exactly when the setup's `γ` is `β a (N − t)`, and no within-period fixed point is needed.

- `dpath_exists_unique`: exactly one path with setups that change by date.
- `consumes_forward`: every household consumes the optimal fraction at every date.
- `stationary_saves`: with an infinite horizon, households save `β` times their resources.

OPEN: non-log felicity, where the rate depends on prices through the certainty equivalent `m`. That needs a function-space fixed point. Not claimed: households foreseeing pool transfers.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 696, 706: non-log households in the loop.
- Nothing in this note stays OPEN.
