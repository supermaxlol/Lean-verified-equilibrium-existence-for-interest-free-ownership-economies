# Stage 512: CrraLow

Status: PROVED

File: [`formal/CrraLow.lean`](../../formal/CrraLow.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 8 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Risk aversion below one.

Stage 504 covers constant relative risk aversion above one. Here household `h` has relative risk aversion
`1 − ε_h` with `0 < ε_h < 1`, so utility is `w^ε/ε` and is finite at zero wealth. The definitions are those of
stage 504 at `δ = −ε`.

(i) `grad_low`: the gradient bound, with a gap that vanishes only at equal state wealth.
(ii) `low_optimal`: portfolios satisfying the Kuhn–Tucker conditions maximise `Σ π W^ε` among affordable portfolios.
(iii) `programme`: the programme, posed on all feasible allocations with positive expected utility, has a maximiser.
(iv) `interior`: at a maximiser every household has positive wealth in every state. Marginal utility is
     unbounded at zero, and a small move towards an interior allocation costs only a multiple of its size.
(v) `low_exists`: an equilibrium exists.
(vi) `low_unique`: state wealth, capacities and prices of financed projects are unique.

Limits: one period. All households are below one here; mixing with those above one, and the cycle, are not covered.
