# Stage 713 — ReserveCover

Status: PARTIAL

File: [`formal/ReserveCover.lean`](../../formal/ReserveCover.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 3 linter warnings, not errors).

Attempt at A3: can a carried reserve, paid out in every state, replace 698's storage asset under joint failure?

## Results
1. `wealth_pos`: with reserve income `y > 0`, state wealth `Σ_j R_{sj} u_j + y` is positive in every state for every
   nonnegative portfolio, even in a state where every project pays zero.
2. `opt_exists`: the household's log-portfolio problem on `{u ≥ 0, q·u = S}` has an optimum whatever the payoffs
   (compact budget set, continuous objective). No covering condition is needed at the household level.

## What fails / OPEN
- The period EQUILIBRIUM (490/680, `SelEq`/`Kelly`) is proved only for wealth coming from asset payoffs. With the
  income term `y` the first-order conditions change (Kelly with an endowment), and 490's existence and uniqueness
  proofs must be redone. Not done. So in the loops storage (703 `storage_cov`) remains the proved route under joint
  failure; the reserve works at the household level only.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 748, 749, 751, 752: reserve replaces storage: period equilibrium (748/749), path (751), uniqueness for one issue (752).
- Uniqueness with two or more issues and the merge into the 703/711 loops stay OPEN.
