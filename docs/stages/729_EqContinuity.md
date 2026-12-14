# Stage 729 — EqContinuity

Status: PROVED

File: [`formal/EqContinuity.lean`](../../formal/EqContinuity.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx).

This is the B3 wiring. `eq_continuous`: under 724's uniform primitive bounds and continuous beliefs, payoffs and
savings, a unique period equilibrium moves continuously in the parameters. The proof chains 724 (floor ε and a
compact box), 722 (closed floored graph) and 651 `cont_of_unique`.

Once 722, 724 and 729 are compiled in this release, B3 is CLOSED for the parameter families covered by these bounds. The bounds
hold for every 507 setup that has 698's storage asset.
