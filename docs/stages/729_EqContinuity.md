# Stage 729 — EqContinuity

Status: PARTIAL

File: [`formal/EqContinuity.lean`](../../formal/EqContinuity.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx).

This is the B3 wiring. `eq_continuous`: under 724's uniform primitive bounds and continuous beliefs, payoffs and
savings, a unique period equilibrium moves continuously in the parameters. The proof chains 724 (floor ε and a
compact box), 722 (closed floored graph) and 651 `cont_of_unique`.

A unique period equilibrium `f τ` at every parameter is supplied by hypothesis `hU`; this stage proves its continuity under 724's bounds. Existence and uniqueness are not proved here, and B3 is not closed by this stage alone. The bounds hold for every 507 setup that has 698's storage asset.
